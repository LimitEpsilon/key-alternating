import KeyAlternating.Compact.Multiplier
import KeyAlternating.SupportTV

/-!
# The extra bit delays mixing

A difference in the extra bit alone takes a deterministic first step. At
the next step the output tag and bit together take at most half as many
values as there are input tags. This holds for any final linear map.
-/

open Finset

namespace KeyAlternating.CompactMultiplier

private lemma deterministic_step {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (a d : V) (h : ∀ x, P (x+a) - P x = d) :
    diffLaw P 2 a = diffLaw P 1 d := by
  have step (b : V) : kernel P a b = if d = b then 1 else 0 := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    simp only [kernel, law, h, sum_const, card_univ, nsmul_eq_mul]
    split_ifs <;> simp [hn]
  funext b
  simp [diffLaw, ite_mul, step]

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X]

private lemma paired_image {Y : Type*} [DecidableEq Y] (f : X → Y) {u : X} (hu : u ≠ 0)
    (pair : ∀ v, f (v+u) = f v) : 2 * #(univ.image f) ≤ Fintype.card X := by
  have two (y : Y) (hy : y ∈ univ.image f) : 2 ≤ #{v | f v = y} := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    have ne : v ≠ v+u := fun h => hu (add_left_cancel (h.symm.trans (add_zero v).symm))
    rw [← card_pair ne]
    exact card_le_card (by simp [insert_subset_iff, pair])
  have bound := sum_le_sum two
  rw [sum_const, smul_eq_mul, mul_comm, sum_card_fiberwise_eq_card_filter] at bound
  exact bound.trans (card_le_univ _)

variable [Module (ZMod 2) X] [AddCommGroup I] [Fintype I] [DecidableEq I] [Module (ZMod 2) I]
    (F : Equiv.Perm X) (g : X → I) (L : (X × X × I) ≃+ (X × X × I))

/-- For any input difference, the tag and bit together lose at least a factor of two. -/
private lemma support_bound (P : Equiv.Perm (X × X × I)) (H : X → X → X)
    (apply : ∀ x v b, P (x,v,b) = L (F v, H x v, b + g v)) (d : X × X × I) :
    2 * #(rowSupport P d) ≤ Fintype.card X ^ 2 := by
  obtain ⟨w,i,j⟩ := d
  let f := fun v => (F (v+i) - F v, j + (g (v+i) - g v))
  have pairs : 2 * #(univ.image f) ≤ Fintype.card X := by
    by_cases hi : i = 0
    · exact paired_image f one_ne_zero (by simp [f,hi])
    · apply paired_image f hi
      intro v
      simp only [f, add_assoc v i i, two_add_self, add_zero, two_sub_eq_add]
      rw [add_comm (F v), add_comm (g v)]
  let put := fun p : (X × I) × X => L (p.1.1, p.2, p.1.2)
  have sub : rowSupport P (w,i,j) ⊆ ((univ.image f) ×ˢ univ).image put := by
    intro y hy
    obtain ⟨⟨x,v,b⟩,hx⟩ := Finset.card_pos.mp (mem_filter.mp hy).2
    let t := H (x+w) (v+i) - H x v
    refine mem_image.mpr ⟨(f v,t), mem_product.mpr ⟨mem_image_of_mem _ (mem_univ v),
      mem_univ t⟩, ?_⟩
    rw [← (mem_filter.mp hx).2, Prod.mk_add_mk, Prod.mk_add_mk, apply, apply, ← map_sub]
    simp only [put, f, t, Prod.mk_sub_mk, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      true_and]
    abel
  have card := (card_le_card sub).trans card_image_le
  rw [card_product, card_univ] at card
  refine (Nat.mul_le_mul_left 2 card).trans ?_
  rw [← mul_assoc, sq]
  exact Nat.mul_le_mul_right _ pairs

local notation "r" => (Fintype.card X : ℝ)

/-- A difference in the bit alone witnesses the lower bound after two transitions. -/
theorem odd_worst_two [CharP X 2] (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (L : (X × X × I) ≃+ (X × X × I)) (hl : Fintype.card I = 2) :
    1 - (r^2 / 2) / (2*r^2 - 1) ≤ worst (hybrid F g A ha c L) 2 := by
  let P := hybrid F g A ha c L
  let H := fun x v => (if v = 0 then 1 else (a/v)^2) * A x + (if v = 0 then c else 0)
  have hp : ∀ x v b, P (x,v,b) = L (F v, H x v, b + g v) := hybrid_apply F g A ha c L
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨bit,hb⟩ := exists_ne (0 : I)
  let a₀ : X × X × I := (0,0,bit)
  have nz : a₀ ≠ 0 := by simp [a₀, Prod.mk_eq_zero, hb]
  have step (u : X × X × I) : P (u+a₀) - P u = L a₀ := by
    obtain ⟨x,v,b⟩ := u
    simp only [a₀, Prod.mk_add_mk, add_zero, hp, ← map_sub, Prod.mk_sub_mk, sub_self,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    abel
  refine le_trans ?_ (tv_le_worst P 2 nz)
  rw [deterministic_step P a₀ (L a₀) step,
    tv_one_eq_support P ((map_ne_zero_iff L L.injective).mpr nz)]
  have card : (Fintype.card (X × X × I) : ℝ) = 2*r^2 := by
    rw [Fintype.card_prod, Fintype.card_prod, hl]
    push_cast
    ring
  have hn : 1 ≤ r := by exact_mod_cast Fintype.card_pos
  rw [card]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by nlinarith)
  have bound : 2 * (#(rowSupport P (L a₀)) : ℝ) ≤ r^2 := by
    exact_mod_cast support_bound F g L P H hp (L a₀)
  linarith

/-- The same obstruction applies to the original multiplier rule. -/
theorem odd_repeated_worst_two [CharP X 2] (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (L : (X × X × I) ≃+ (X × X × I)) (hl : Fintype.card I = 2) :
    1 - (r^2 / 2) / (2*r^2 - 1) ≤ worst (repeated F g A ha c L) 2 := by
  simpa only [worst, diffLaw_hybrid] using odd_worst_two F g A ha c L hl

end KeyAlternating.CompactMultiplier
