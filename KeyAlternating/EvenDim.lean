import KeyAlternating.Gap

/-!
# Condition (★) is impossible in even dimension

This file shows that condition (★) forces `N ≡ 2 (mod 3)`, so `N = 2 ^ n` with `n` odd. With
`Gap.lean`, each permutation in even dimension `n ≥ 2` has a one-step factor of at least
`1 / N + 4 / N ^ 2`, that is `N * σ ≥ √(N + 4)`.

## Main definitions

* `walsh`: the Walsh transform `W u w = ∑ x, chi (u x + w (P x))` for two linear forms.

## Main results

* `sum_walsh_sq`: for each `u`, the sum of `W u w ^ 2` over `w` is `|Dual| * N`.
* `sum_walsh_four_of_star`: under condition (★) and `u ≠ 0`, the sum of `W u w ^ 4` over `w` is
  `|Dual| * 2 * N ^ 2`.
* `card_mod_three_of_star`: condition (★) gives `N % 3 = 2`.
* `not_star_of_even`: in even dimension, no permutation satisfies condition (★).
* `even_gap`: in even dimension `n ≥ 2`, the one-step factor is at least `(N + 4 * √2) / N ^ 2`.

## Notes

The proof uses only the rows of the Gram matrix. Under condition (★) the sum
`d b = ∑ a, chi (u a) * ddt P a b` has `∑ b, d b ^ 2 = 2 * N ^ 2`. This sum is also the sum of
`W u w ^ 4` over `w`, divided by `|Dual|`. Each integer satisfies `z ^ 4 ≡ z ^ 2 (mod 3)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- The linear forms of a finite vector space over `𝔽₂` form a finite type. -/
instance : Finite (Module.Dual (ZMod 2) V) :=
  Finite.of_injective (fun f : Module.Dual (ZMod 2) V => (f : V → ZMod 2)) DFunLike.coe_injective

attribute [local instance] Fintype.ofFinite Classical.decEq

local notation "Dual" => Module.Dual (ZMod 2) V

local notation "q" => (Fintype.card V : ℤ)

local notation "D" => (Fintype.card (Module.Dual (ZMod 2) V) : ℤ)

/-- A finite vector space over `𝔽₂` has no element of order 3, so 3 does not divide its size. -/
lemma not_three_dvd_card (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] :
    ¬ 3 ∣ Fintype.card W := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 3 h
  have h2 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, two_add_self])
  rw [hx] at h2
  omega

/-- The sum of `chi (w z)` over all linear forms `w` is `|Dual|` for `z = 0`, and 0 otherwise. -/
lemma sum_dual_chi (z : V) :
    ∑ w : Dual, chi (w z) = if z = 0 then D else 0 := by
  split_ifs with hz
  · subst hz; simp [chi]
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Dual, w₀ z ≠ 0 := by
      by_contra h; push Not at h
      exact hz ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) z).mp h)
    have he1 : w₀ z = 1 := ZMod2_eq_one_of_ne_zero hw₀
    have h1 : ∑ w : Dual, chi ((w + w₀) z) = ∑ w : Dual, chi (w z) :=
      Equiv.sum_comp (Equiv.addRight w₀) (fun w : Dual => chi (w z))
    have h2 : ∑ w : Dual, chi ((w + w₀) z) = -∑ w : Dual, chi (w z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [LinearMap.add_apply, he1]
      generalize w z = x
      revert x; decide
    linarith

/-- The Walsh transform of `P` at the linear forms `u` and `w`. -/
def walsh (P : Equiv.Perm V) (u w : Dual) : ℤ := ∑ x, chi (u x + w (P x))

/-- The square of the Walsh transform as a sum over pairs `x, x + a`. -/
lemma walsh_sq (P : Equiv.Perm V) (u w : Dual) :
    walsh P u w ^ 2 = ∑ x, ∑ a, chi (u a) * chi (w (P (x + a) - P x)) := by
  rw [walsh, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addLeft, map_add, map_sub]
  generalize u x = s₁
  generalize u a = s₂
  generalize w (P x) = s₃
  generalize w (P (x + a)) = s₄
  revert s₁ s₂ s₃ s₄; decide

/-- **Parseval.** For each `u`, the sum of `W u w ^ 2` over `w` is `|Dual| * N`. -/
theorem sum_walsh_sq (P : Equiv.Perm V) (u : Dual) :
    ∑ w : Dual, walsh P u w ^ 2 = D * q := by
  simp_rw [walsh_sq]
  calc ∑ w : Dual, ∑ x, ∑ a, chi (u a) * chi (w (P (x + a) - P x))
      = ∑ x, ∑ a, chi (u a) * ∑ w : Dual, chi (w (P (x + a) - P x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ x : V, D := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [sum_dual_chi]
        rw [Finset.sum_eq_single 0]
        · simp [chi]
        · intro a _ ha
          have : P (x + a) - P x ≠ 0 := by
            intro h; apply ha
            exact add_eq_left.mp (P.injective (sub_eq_zero.mp h))
          simp [this]
        · simp
    _ = D * q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The sum `d b = ∑ a, chi (u a) * ddt P a b`. -/
def dsum (P : Equiv.Perm V) (u : Dual) (b : V) : ℤ := ∑ a, chi (u a) * ddt P a b

/-- The sum `d z` counts the pairs `x, x + a` with output difference `z`, with sign `chi (u a)`. -/
lemma dsum_eq (P : Equiv.Perm V) (u : Dual) (z : V) :
    dsum P u z = ∑ x, ∑ a, if P (x + a) - P x = z then chi (u a) else 0 := by
  simp only [dsum, ddt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]

/-- The square of the Walsh transform in terms of the sums `d`. -/
lemma walsh_sq_eq_dsum (P : Equiv.Perm V) (u w : Dual) :
    walsh P u w ^ 2 = ∑ z, dsum P u z * chi (w z) := by
  rw [walsh_sq]
  simp_rw [dsum_eq, Finset.sum_mul, ite_mul, zero_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The fourth power of the Walsh transform, summed over `w`, is `|Dual|` times the sum of
`d z ^ 2`. -/
theorem sum_walsh_four (P : Equiv.Perm V) (u : Dual) :
    ∑ w : Dual, walsh P u w ^ 4 = D * ∑ z, dsum P u z ^ 2 := by
  have h4 : ∀ w, walsh P u w ^ 4 = ∑ z, ∑ z', dsum P u z * dsum P u z' * chi (w (z + z')) := by
    intro w
    rw [show walsh P u w ^ 4 = (walsh P u w ^ 2) ^ 2 by ring, walsh_sq_eq_dsum, sq,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [map_add, chi_add]; ring
  simp_rw [h4]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset Dual)), ← Finset.mul_sum, sum_dual_chi]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : ∀ z' : V, z + z' = 0 ↔ z' = z := fun z' => by
    rw [← two_sub_eq_add, sub_eq_zero, eq_comm]
  simp_rw [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Under condition (★), the integer Gram identity holds on the nonzero differences. -/
lemma gram_int_of_star (P : Equiv.Perm V) (hP : Star P) {a c : V} (ha : a ≠ 0) (hc : c ≠ 0) :
    (∑ b, (ddt P a b : ℤ) * ddt P c b) = q * (1 + if a = c then 1 else 0) := by
  have hpos := card_pos (G := V)
  have h := gram_eq_of_star P hP ha hc
  rw [gram_eq_ddt] at h
  have hr : (∑ b, (ddt P a b : ℝ) * ddt P c b) =
      (Fintype.card V : ℝ) * (1 + if a = c then 1 else 0) := by
    rw [div_eq_iff (by positivity)] at h
    rw [h]; split_ifs <;> field_simp
  exact_mod_cast hr

/-- The difference table at the input difference 0. -/
lemma ddt_zero_left (P : Equiv.Perm V) (b : V) :
    (ddt P 0 b : ℤ) = if b = 0 then q else 0 := by
  by_cases hb : b = 0
  · subst hb; simp [ddt]
  · rw [ite_eq_right hb]
    have : ddt P 0 b = 0 := by
      rw [ddt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx; apply hb; rw [← hx]; simp
    simp [this]

/-- The difference table at the output difference 0, for a nonzero input difference. -/
lemma ddt_zero_right (P : Equiv.Perm V) {c : V} (hc : c ≠ 0) : ddt P c 0 = 0 := by
  rw [ddt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx; apply hc
  exact add_eq_left.mp (P.injective (sub_eq_zero.mp hx))

/-- Under condition (★), the integer Gram matrix on all differences is
`q * [a ≠ 0] * [c ≠ 0] + q * [a = c] + (q ^ 2 - q) * [a = 0] * [c = 0]`. -/
lemma gram_int_all_of_star (P : Equiv.Perm V) (hP : Star P) (a c : V) :
    (∑ b, (ddt P a b : ℤ) * ddt P c b) =
      q * ((if a = 0 then 0 else 1) * (if c = 0 then 0 else 1)) + q * (if a = c then 1 else 0)
        + (q ^ 2 - q) * ((if a = 0 then 1 else 0) * (if c = 0 then 1 else 0)) := by
  by_cases ha : a = 0
  · subst ha
    simp_rw [ddt_zero_left, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = 0
    · subst hc; simp [ddt]; ring
    · simp [hc, ddt_zero_right P hc, Ne.symm hc]
  · by_cases hc : c = 0
    · subst hc
      have : ∀ b, (ddt P a b : ℤ) * ddt P 0 b = ddt P 0 b * ddt P a b := fun b => mul_comm _ _
      simp_rw [this, ddt_zero_left, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ddt_zero_right P ha]
      simp [ha]
    · rw [gram_int_of_star P hP ha hc]
      simp only [ha, hc, ite_false, mul_one, mul_zero, add_zero]
      split_ifs <;> ring

/-- Under condition (★) and `u ≠ 0`, the sum of `d b ^ 2` is `2 * N ^ 2`. -/
theorem sum_dsum_sq_of_star (P : Equiv.Perm V) (hP : Star P) {u : Dual} (hu : u ≠ 0) :
    ∑ b, dsum P u b ^ 2 = 2 * q ^ 2 := by
  have hexp : ∑ b, dsum P u b ^ 2 =
      ∑ a, ∑ c, chi (u a) * chi (u c) * ∑ b, (ddt P a b : ℤ) * ddt P c b := by
    simp_rw [dsum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  -- The two sums of the character that the expansion needs.
  have h1 : ∑ a : V, chi (u a) * (if a = 0 then 0 else 1) = -1 := by
    have := sum_chi u
    rw [ite_eq_right hu] at this
    have e : ∀ a : V, chi (u a) * (if a = 0 then 0 else 1) = chi (u a) - if a = 0 then 1 else 0 :=
      fun a => by by_cases ha : a = 0 <;> simp [ha, chi]
    simp_rw [e, Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h2 : ∀ a : V, chi (u a) * chi (u a) = 1 := fun a => by
    unfold chi; split_ifs <;> norm_num
  rw [hexp]
  simp_rw [gram_int_all_of_star P hP, mul_add]
  simp only [Finset.sum_add_distrib]
  have t1 : ∑ a, ∑ c, chi (u a) * chi (u c) *
      (q * ((if a = 0 then 0 else 1) * (if c = 0 then 0 else 1))) = q := by
    have : ∀ a c, chi (u a) * chi (u c) * (q * ((if a = 0 then 0 else 1) *
        (if c = 0 then 0 else 1))) = q * ((chi (u a) * (if a = 0 then 0 else 1)) *
        (chi (u c) * (if c = 0 then 0 else 1))) := fun a c => by ring
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, h1]; ring
  have t2 : ∑ a, ∑ c, chi (u a) * chi (u c) * (q * (if a = c then 1 else 0)) = q * q := by
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [show ∀ a : V, chi (u a) * chi (u a) * q = q from fun a => by rw [h2, one_mul]]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have t3 : ∑ a, ∑ c, chi (u a) * chi (u c) *
      ((q ^ 2 - q) * ((if a = 0 then 1 else 0) * (if c = 0 then 1 else 0))) = q ^ 2 - q := by
    rw [Finset.sum_eq_single 0 (fun a _ ha => Finset.sum_eq_zero fun c _ => by simp [ha])
      (by simp)]
    rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [hc]) (by simp)]
    simp [chi]
  rw [t1, t2, t3]
  ring

/-- Under condition (★) and `u ≠ 0`, the sum of `W u w ^ 4` over `w` is `|Dual| * 2 * N ^ 2`. -/
theorem sum_walsh_four_of_star (P : Equiv.Perm V) (hP : Star P) {u : Dual} (hu : u ≠ 0) :
    ∑ w : Dual, walsh P u w ^ 4 = D * (2 * q ^ 2) := by
  rw [sum_walsh_four, sum_dsum_sq_of_star P hP hu]

/-- **Condition (★) forces `N ≡ 2 (mod 3)`.** Each integer satisfies `z ^ 4 ≡ z ^ 2 (mod 3)`,
so `|Dual| * N * (2 * N - 1)` is a multiple of 3. Neither `|Dual|` nor `N` is. -/
theorem card_mod_three_of_star (P : Equiv.Perm V) (hP : Star P)
    (hV : 2 ≤ Fintype.card V) : Fintype.card V % 3 = 2 := by
  -- A nonzero linear form exists, because `V` has a nonzero element.
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [h x, h y]
    omega
  obtain ⟨u, hu⟩ : ∃ u : Dual, u v ≠ 0 := by
    by_contra h; push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) v).mp h)
  have hu0 : u ≠ 0 := fun h => hu (by rw [h]; rfl)
  have h4 := sum_walsh_four_of_star P hP hu0
  have h2 := sum_walsh_sq P u
  -- Reduce modulo 3.
  have hmod : (3 : ℤ) ∣ ∑ w : Dual, (walsh P u w ^ 4 - walsh P u w ^ 2) := by
    refine Finset.dvd_sum fun w _ => ?_
    have h3 : ((walsh P u w ^ 4 - walsh P u w ^ 2 : ℤ) : ZMod 3) = 0 := by
      push_cast
      generalize ((walsh P u w : ℤ) : ZMod 3) = t
      revert t; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3
  rw [Finset.sum_sub_distrib, h4, h2] at hmod
  have hfac : D * (2 * q ^ 2) - D * q = D * q * (2 * q - 1) := by ring
  rw [hfac] at hmod
  have hp : Prime (3 : ℤ) := Int.prime_three
  have hD : ¬ (3 : ℤ) ∣ D := by
    intro h; apply not_three_dvd_card Dual; exact_mod_cast h
  have hq : ¬ (3 : ℤ) ∣ q := by
    intro h; apply not_three_dvd_card V; exact_mod_cast h
  rcases hp.dvd_or_dvd hmod with h | h
  · rcases hp.dvd_or_dvd h with h' | h'
    · exact absurd h' hD
    · exact absurd h' hq
  · omega

/-- **Even dimension.** If `N = 2 ^ n` with `n` even, no permutation satisfies condition (★). -/
theorem not_star_of_even (P : Equiv.Perm V) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hV : Fintype.card V = 2 ^ n) : ¬ Star P := by
  intro hP
  have h := card_mod_three_of_star P hP (by rw [hV]; exact Nat.le_self_pow hn0 2)
  rw [hV] at h
  obtain ⟨k, rfl⟩ := hn
  have : 2 ^ (k + k) % 3 = 1 := by
    rw [← two_mul, pow_mul]; norm_num [Nat.pow_mod]
  omega

/-- **Even-dimension bound.** If `N = 2 ^ n` with `n ≥ 2` even, each permutation has a one-step
factor of at least `(N + 4 * √2) / N ^ 2`. Equivalently, `N * σ ≥ √(N + 4 * √2)`. -/
theorem even_gap (P : Equiv.Perm V) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hV : Fintype.card V = 2 ^ n) {c : ℝ} (hc : Contracts P c) :
    ((Fintype.card V : ℝ) + 4 * Real.sqrt 2) / (Fintype.card V : ℝ) ^ 2 ≤ c := by
  have h2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have h4 : 4 ∣ Fintype.card V := by
    rw [hV]; exact (Nat.pow_dvd_pow 2 h2 : 2 ^ 2 ∣ 2 ^ n)
  have h4' : 4 ≤ Fintype.card V := by
    rw [hV]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2
  exact gap P h4 h4' (not_star_of_even P hn hn0 hV) hc

end KeyAlternating
