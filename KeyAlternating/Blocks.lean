import KeyAlternating.Gap

/-!
# Blocks and the rotation of pairings

Each affine plane `{b, b + β, b + β', b + β + β'}` of output values pulls back under `P` to a
block of 4 inputs. The blocks form a Steiner quadruple system on `V`: each 3 inputs lie in
exactly one block. A block `{x₁, x₂, x₃, x₄}` has three pairings into two pairs, and each pairing
gives the two input differences of a pair of rows of the difference table. So the entries of the
Gram matrix count blocks with a marked pairing.

The three pairings of a block are permuted cyclically, and the cycle has no fixed point. This
file uses the cycle to show that each anti-diagonal sum of the Gram deviation `Δ` is
`-N * (N - 2)` modulo 3, in each dimension. In even dimension `N ≡ 1 (mod 3)`, so each
anti-diagonal sum is not a multiple of 3. This gives anti-sparsity without the Walsh transform.

## Main definitions

* `sol P s`: the triples `(x, a, y)` with `a ∉ {0, s}` and
  `P x + P (x + a) + P y + P (y + (a + s)) = 0`. Each one is a block with a marked pairing.
* `rot s`: the rotation `(x, a, y) ↦ (x, x + y + a + s, x + a)` of the pairings.
* `antidiag P s`: the sum of `Δ a a'` over the nonzero `a, a'` with `a + a' = s`.

## Main results

* `card_sol_eq`: `|sol P s| = Σ_{a ∉ {0, s}} Σ_b D(a, b) * D(a + s, b)`.
* `three_dvd_card_sol`: `|sol P s|` is a multiple of 3, because `rot s` has order 3 and no fixed
  point on `sol P s`.
* `three_dvd_antidiag_add`: `3 ∣ antidiag P s + N * (N - 2)` for `s ≠ 0`, in each dimension.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-! ### Arithmetic in characteristic 2 -/

/-- In characteristic 2, `n • x` depends only on the parity of `n`. -/
lemma zsmul_char2 (n : ℤ) (x : V) : n • x = if n % 2 = 0 then 0 else x := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [two_mul, add_zsmul, ← zsmul_add, two_add_self, zsmul_zero]
    split_ifs with h
    · rfl
    · omega
  · rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, two_add_self, zsmul_zero, zero_add, one_zsmul,
      ite_eq_right (by omega)]

/-- Normalize a sum in characteristic 2. -/
macro "char2" : tactic =>
  `(tactic| ((try abel_nf) <;> (try simp only [zsmul_char2]) <;> (try norm_num)))

lemma eq_of_add_eq_zero' {x y : V} (h : x + y = 0) : x = y := by
  rw [← two_sub_eq_add, sub_eq_zero] at h; exact h

/-! ### The solution set and the rotation -/

/-- The blocks with a marked pairing whose input sum is `s`: the triples `(x, a, y)` with
`a ∉ {0, s}` and `P x + P (x + a) + P y + P (y + (a + s)) = 0`. -/
def sol (P : Equiv.Perm V) (s : V) : Finset (V × V × V) :=
  univ.filter fun t => t.2.1 ≠ 0 ∧ t.2.1 + s ≠ 0 ∧
    P t.1 + P (t.1 + t.2.1) + P t.2.2 + P (t.2.2 + (t.2.1 + s)) = 0

/-- The rotation of the pairings of a block. The points `x, x + a, y, y + a + s` keep their
places, and the partner of `x` moves from `x + a` to `y + a + s`. -/
def rot (s : V) (t : V × V × V) : V × V × V :=
  (t.1, t.1 + t.2.2 + t.2.1 + s, t.1 + t.2.1)

lemma rot_rot_rot (s : V) (t : V × V × V) : rot s (rot s (rot s t)) = t := by
  obtain ⟨x, a, y⟩ := t
  simp only [rot, Prod.mk.injEq, true_and]
  constructor <;> char2

lemma rot_mem (P : Equiv.Perm V) {s : V} (hs : s ≠ 0) {t : V × V × V} (ht : t ∈ sol P s) :
    rot s t ∈ sol P s := by
  obtain ⟨x, a, y⟩ := t
  simp only [sol, mem_filter, mem_univ, true_and, rot] at ht ⊢
  obtain ⟨ha, has, heq⟩ := ht
  have h1 : x + (x + y + a + s) = y + (a + s) := by char2
  have h2 : x + a + (x + y + a + s + s) = y := by char2
  refine ⟨?_, ?_, ?_⟩
  · -- If `x + y + a + s = 0`, then `y + (a + s) = x`, so `P (x + a) = P y` and `s = 0`.
    intro h0
    have hx : y + (a + s) = x := by rw [← h1, h0, add_zero]
    rw [hx] at heq
    have h3 : P (x + a) = P y := by
      apply eq_of_add_eq_zero'
      rw [← heq]; char2
    have hy : x + a = y := P.injective h3
    apply hs
    rw [← hy] at hx
    rw [show s = x + a + (a + s) + x by char2, hx]; char2
  · -- If `x + y + a + s + s = 0`, then `y = x + a`, so `P x = P (x + s)` and `s = 0`.
    intro h0
    have hy : y = x + a := by
      apply (eq_of_add_eq_zero' (x := x + a) (y := y) _).symm
      rw [← h0]; char2
    rw [hy, show x + a + (a + s) = x + s by char2] at heq
    have h3 : P x = P (x + s) := by
      apply eq_of_add_eq_zero'
      rw [← heq]; char2
    apply hs
    rw [show s = x + (x + s) by char2, ← P.injective h3]; char2
  · rw [h1, h2, ← heq]; char2

/-- `rot s` has no fixed point on `sol P s`. -/
lemma rot_ne (P : Equiv.Perm V) {s : V} {t : V × V × V} (ht : t ∈ sol P s) : rot s t ≠ t := by
  obtain ⟨x, a, y⟩ := t
  simp only [sol, mem_filter, mem_univ, true_and] at ht
  intro h
  simp only [rot, Prod.mk.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := h
  apply ht.2.1
  rw [← h2] at h1
  rw [show a + s = x + (x + a) + a + s + a by char2, h1]; char2

/-- **The rotation argument.** `|sol P s|` is a multiple of 3 for `s ≠ 0`. -/
theorem three_dvd_card_sol (P : Equiv.Perm V) {s : V} (hs : s ≠ 0) : 3 ∣ (sol P s).card := by
  let σ : Equiv.Perm (sol P s) :=
    { toFun := fun t => ⟨rot s t, rot_mem P hs t.2⟩
      invFun := fun t => ⟨rot s (rot s t), rot_mem P hs (rot_mem P hs t.2)⟩
      left_inv := fun t => Subtype.ext (rot_rot_rot s t)
      right_inv := fun t => Subtype.ext (rot_rot_rot s t) }
  have hσ : σ ^ 3 ^ 1 = 1 := by
    refine Equiv.ext fun t => Subtype.ext ?_
    have e : (σ ^ 3 ^ 1) t = σ (σ (σ t)) := by
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
    rw [e]
    exact rot_rot_rot s t
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  by_contra h
  have h' : ¬ 3 ∣ Fintype.card (sol P s) := by rwa [Fintype.card_coe]
  obtain ⟨t, ht⟩ := Equiv.Perm.exists_fixed_point_of_prime h' hσ
  exact rot_ne P t.2 (congrArg Subtype.val ht)

/-! ### Counting the solutions with the difference table -/

/-- In characteristic 2, `A = B` exactly when `A + B = 0`. -/
lemma eq_iff_add_eq_zero' (A B : V) : A = B ↔ A + B = 0 := by
  constructor
  · rintro rfl; exact two_add_self A
  · exact eq_of_add_eq_zero'

/-- The Gram entry counts pairs: `Σ_b D(a, b) * D(a', b)` is the number of `(x, y)` with
`P x + P (x + a) + P y + P (y + a') = 0`. -/
lemma sum_ddt_mul (P : Equiv.Perm V) (a a' : V) :
    ∑ b, (ddt P a b : ℤ) * ddt P a' b =
      ∑ x, ∑ y, if P x + P (x + a) + P y + P (y + a') = 0 then 1 else 0 := by
  have hd : ∀ c b, (ddt P c b : ℤ) = ∑ u, if P (u + c) - P u = b then 1 else 0 := by
    intro c b
    simp only [ddt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hd, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have key : (P (y + a') - P y = P (x + a) - P x) ↔
      P x + P (x + a) + P y + P (y + a') = 0 := by
    rw [two_sub_eq_add, two_sub_eq_add, eq_iff_add_eq_zero']
    constructor <;> intro h <;> rw [← h] <;> char2
  by_cases h : P x + P (x + a) + P y + P (y + a') = 0
  · rw [ite_eq_left (key.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt key.mp h), ite_eq_right h]

/-- The sum of `Δ a a'` over the nonzero `a, a'` with `a + a' = c`. -/
def antidiag (P : Equiv.Perm V) (c : V) : ℤ :=
  ∑ a, ∑ a', if a = 0 ∨ a' = 0 then 0 else if a + a' = c then delta P a a' else 0

/-- `|sol P s|` as a sum over `a`. -/
lemma card_sol_eq (P : Equiv.Perm V) (s : V) :
    ((sol P s).card : ℤ) = ∑ a, if a = 0 ∨ a + s = 0 then 0 else
      ∑ b, (ddt P a b : ℤ) * ddt P (a + s) b := by
  have e1 : ((sol P s).card : ℤ) = ∑ x, ∑ a, ∑ y,
      if a ≠ 0 ∧ a + s ≠ 0 ∧ P x + P (x + a) + P y + P (y + (a + s)) = 0 then 1 else 0 := by
    rw [sol, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    simp
  rw [e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = 0 ∨ a + s = 0
  · rw [ite_eq_left h]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rcases h with h | h <;> simp [h]
  · rw [ite_eq_right h, sum_ddt_mul]
    push Not at h
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [h.1, h.2]

/-- **The anti-diagonal sums.** For `s ≠ 0`, `antidiag P s = |sol P s| - N * (N - 2)`. -/
theorem antidiag_eq (P : Equiv.Perm V) {s : V} (hs : s ≠ 0) :
    antidiag P s = (sol P s).card - Fintype.card V * (Fintype.card V - 2) := by
  have hsa : ∀ a : V, a + s = 0 ↔ a = s := fun a => (eq_iff_add_eq_zero' a s).symm
  have hrow : ∀ a, (∑ a', if a = 0 ∨ a' = 0 then 0 else
      if a + a' = s then delta P a a' else 0) =
      if a = 0 ∨ a + s = 0 then 0 else delta P a (a + s) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have hiff : ∀ a', a + a' = s ↔ a' = a + s := fun a' => by
        rw [eq_iff_add_eq_zero', eq_iff_add_eq_zero' a']
        constructor <;> intro h <;> rw [← h] <;> char2
      simp_rw [hiff]
      rw [Finset.sum_eq_single (a + s)]
      · simp [ha]
      · intro a' _ hne; simp [hne]
      · simp
  have hdelta : ∀ a, a + s ≠ 0 → delta P a (a + s) =
      ∑ b, (ddt P a b : ℤ) * ddt P (a + s) b - Fintype.card V := by
    intro a _
    have hne : a ≠ a + s := by
      intro h; apply hs
      rw [eq_iff_add_eq_zero'] at h; rw [← h]; char2
    rw [delta, ite_eq_right hne, mul_one]
  have hsplit : ∀ a, (if a = 0 ∨ a + s = 0 then 0 else delta P a (a + s)) =
      (if a = 0 ∨ a + s = 0 then 0 else ∑ b, (ddt P a b : ℤ) * ddt P (a + s) b) -
        ((Fintype.card V : ℤ) - ((if a = 0 then (Fintype.card V : ℤ) else 0) +
          (if a = s then (Fintype.card V : ℤ) else 0))) := by
    intro a
    by_cases h0 : a = 0
    · subst h0; simp [Ne.symm hs]
    · by_cases h1 : a = s
      · subst h1; simp [h0, two_add_self]
      · have h1' : a + s ≠ 0 := fun h => h1 ((hsa a).mp h)
        rw [ite_eq_right (by tauto), ite_eq_right (by tauto), hdelta a h1', ite_eq_right h0,
          ite_eq_right h1]
        ring
  unfold antidiag
  rw [Finset.sum_congr rfl fun a _ => hrow a, Finset.sum_congr rfl fun a _ => hsplit a,
    Finset.sum_sub_distrib, ← card_sol_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ]
  simp only [Finset.mem_univ, ite_true, nsmul_eq_mul]
  ring

/-- **Anti-diagonals modulo 3.** In each dimension and for `s ≠ 0`,
`antidiag P s ≡ -N * (N - 2) (mod 3)`. -/
theorem three_dvd_antidiag_add (P : Equiv.Perm V) {s : V} (hs : s ≠ 0) :
    (3 : ℤ) ∣ antidiag P s + Fintype.card V * (Fintype.card V - 2) := by
  rw [antidiag_eq P hs, sub_add_cancel]
  exact_mod_cast three_dvd_card_sol P hs

end KeyAlternating
