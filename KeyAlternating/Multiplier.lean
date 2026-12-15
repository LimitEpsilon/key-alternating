import KeyAlternating.Subspace

/-!
# A public permutation with a repeated multiplier

The tag selects a permutation of the data word. A linear map selects the order
of the output differences. The tag determines a test for the one-step factor.
-/

open Finset

namespace KeyAlternating

/-- Each kernel contracts the squared two-norm by a factor of at most 1. -/
theorem contracts_one {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Module (ZMod 2) V] (P : Equiv.Perm V) : Contracts P 1 := by
  intro f _ _
  have bound (b : V) : (∑ a, f a * kernel P a b) ^ 2 ≤ ∑ a, f a ^ 2 * kernel P a b := by
    let m := ∑ a, f a * kernel P a b
    have h := sum_nonneg (s := univ) fun a _ =>
      mul_nonneg (sq_nonneg (f a - m)) (kernel_nonneg P a b)
    have e (a : V) : (f a - m) ^ 2 * kernel P a b = f a ^ 2 * kernel P a b -
        2*m*(f a * kernel P a b) + m^2 * kernel P a b := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_kernel_left] at h
    unfold m at h
    linarith
  refine (sum_le_sum (fun b _ => bound b)).trans (le_of_eq ?_)
  rw [sum_comm]
  have row (a : V) : ∑ b, kernel P a b = 1 := sum_law _
  simp only [← mul_sum, row, mul_one, one_mul]

variable {X I : Type*} [Field X] [DecidableEq X] [AddCommGroup I]

/-- The tags 0 and `a` both select the multiplier 1. -/
def multiplier (a v : X) : X := if v = 0 then 1 else v / a

/-- The choice of multiplier gives a permutation of the data word. -/
lemma multiplier_ne_zero {a : X} (ha : a ≠ 0) (v : X) : multiplier a v ≠ 0 := by
  unfold multiplier
  split_ifs with h
  · exact one_ne_zero
  · exact div_ne_zero h ha

/-- The data word and the tag have the same size. The last coordinate holds the optional bit. -/
def repeated (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X)
    {a : X} (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) :
    Equiv.Perm (X × X × I) :=
  let raw : Equiv.Perm (X × X × I) :=
    { toFun := fun (x, v, b) =>
        (F v, multiplier a v * A x + (if v = 0 then c else 0), b + g v)
      invFun := fun (j, y, w) =>
        let v := F.symm j
        (A.symm ((y - (if v = 0 then c else 0)) / multiplier a v), v, w - g v)
      left_inv := by
        rintro ⟨x, v, b⟩
        simp [mul_div_cancel_left₀ _ (multiplier_ne_zero ha v)]
      right_inv := by
        rintro ⟨j, y, w⟩
        simp [mul_div_cancel₀ _ (multiplier_ne_zero ha _)] }
  raw.trans L.toEquiv

/-- The output difference determines whether the input tags agree. -/
theorem repeated_tag (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X)
    {a : X} (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I))
    (z d : X × X × I) :
    (L.symm (repeated F g A ha c L (z + d) - repeated F g A ha c L z)).1 = 0 ↔
      d.2.1 = 0 := by
  simp [repeated, map_sub, sub_eq_zero]

variable [Fintype X] [Fintype I] [DecidableEq I] [Module (ZMod 2) X] [Module (ZMod 2) I]

/-- The equal tags give a lower bound of 1 on the one-step factor. -/
theorem repeated_factor (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X)
    {a : X} (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I))
    {s : ℝ} (hs : Contracts (repeated F g A ha c L) s) : 1 ≤ s := by
  let P := repeated F g A ha c L
  let U : Finset (X × X × I) := {d : X × X × I | d ≠ 0 ∧ d.2.1 = 0}
  let B : Finset (X × X × I) := {d : X × X × I | d ≠ 0 ∧ (L.symm d).1 = 0}
  let swap : Equiv.Perm (X × X × I) :=
    ⟨fun (x,v,b) => (v,x,b), fun (x,v,b) => (v,x,b), by intro; rfl, by intro; rfl⟩
  have e : U.map (swap.trans L.toEquiv).toEmbedding = B := by
    ext d
    obtain ⟨⟨x,v,b⟩, rfl⟩ := (swap.trans L.toEquiv).surjective d
    rw [mem_map_equiv]
    simp [U, B, swap, Prod.mk_eq_zero]
    tauto
  have card : B.card = U.card := by rw [← e, card_map]
  have pos : 0 < U.card := Finset.card_pos.mpr ⟨(a,0,0), by simp [U, Prod.mk_eq_zero, ha]⟩
  have small : U.card < (univ.erase (0 : X × X × I)).card := by
    apply card_lt_card
    refine ⟨fun d hd => mem_erase.mpr ⟨(mem_filter.mp hd).2.1, mem_univ _⟩, ?_⟩
    intro h
    have := h (show (0,a,0) ∈ univ.erase (0 : X × X × I) by simp [Prod.mk_eq_zero, ha])
    simp [U, ha] at this
  rw [card_erase_of_mem (mem_univ _), card_univ] at small
  have mass : ∀ d ∈ U, ∑ b ∈ B, kernel P d b = 1 := by
    intro d hd
    obtain ⟨hd0, hdv⟩ := (mem_filter.mp hd).2
    have support (z : X × X × I) : P (z + d) - P z ∈ B := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, (repeated_tag F g A ha c L z d).mpr hdv⟩
      exact sub_ne_zero.mpr (P.injective.ne (by simpa using hd0))
    have h := sum_law_mul (fun z => P (z + d) - P z) (fun b => if b ∈ B then 1 else 0)
    simp only [support, ite_true, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter,
      sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (KeyAlternating.card_pos
        (G := X × X × I)).ne'] at h
    exact h
  have h := rect_le P (by omega) U B (by simp [U]) (by simp [B]) hs
  rw [sum_congr rfl mass, sum_const, nsmul_eq_mul, mul_one, card, ← sq,
    mul_assoc s, ← sq] at h
  have hp : (0 : ℝ) < U.card := by exact_mod_cast pos
  have hl : (U.card : ℝ) < Fintype.card (X × X × I) - 1 := by
    rw [lt_sub_iff_add_lt]
    exact_mod_cast (show U.card + 1 < Fintype.card (X × X × I) by omega)
  have hpos : 0 < (U.card : ℝ) - (U.card : ℝ) ^ 2 / (Fintype.card (X × X × I) - 1) := by
    rw [sub_pos, div_lt_iff₀ (by linarith), sq]
    exact mul_lt_mul_of_pos_left hl hp
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) (sq_pos_of_pos hpos)

end KeyAlternating
