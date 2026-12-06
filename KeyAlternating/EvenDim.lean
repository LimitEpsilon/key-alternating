import KeyAlternating.Gap

/-!
# Condition (★) is impossible in even dimension

This file shows that condition (★) forces `N ≡ 2 (mod 3)`, so `N = 2 ^ n` with `n` odd. With
`Gap.lean`, each permutation in even dimension `n ≥ 2` has a one-step factor of at least
`(N + 4 * √2) / N ^ 2`. The same argument shows more: in even dimension, the deviation `Δ` is
nonzero on each anti-diagonal `a + a' = c`.

## Main definitions

* `walsh`: the Walsh transform `W u w = ∑ x, chi (u x + w (P x))` for two linear forms.
* `qchar`: the quadratic form of `Δ` at a character.
* `antidiag`: the sum of `Δ` along an anti-diagonal `a + a' = c`.

## Main results

* `sum_walsh_sq`: for each `u`, the sum of `W u w ^ 2` over `w` is `|Dual| * N`.
* `sum_ddt_walsh`: rectangle sums of the difference table in the Walsh basis.
* `walsh_conv`: the group law in Fourier form, `∑ s, W u s * W u' (w + s) = |Dual| * W (u + u') w`.
* `qchar_congr`: for each permutation and `u ≠ 0`, `2 * N ^ 2 + qchar u ≡ N (mod 3)`.
* `card_mod_three_of_star`: condition (★) gives `N % 3 = 2`.
* `not_star_of_even`: in even dimension, no permutation satisfies condition (★).
* `even_gap`: in even dimension `n ≥ 2`, the one-step factor is at least `(N + 4 * √2) / N ^ 2`.
* `sum_dsum_sq`: for `u ≠ 0`, the sum of `d b ^ 2` is `2 * N ^ 2 + qchar u`, for each permutation.
* `qchar_mod_three`: in even dimension, `qchar u ≡ -1 (mod 3)` for each `u ≠ 0`.
* `antidiag_not_dvd`: in even dimension, each anti-diagonal sum with `c ≠ 0` is not a multiple
  of 3.
* `exists_delta_antidiag`: so each anti-diagonal with `c ≠ 0` has a nonzero entry of `Δ`.

## Notes

The proof uses only the rows of the Gram matrix. For each permutation, the sum
`d b = ∑ a, chi (u a) * ddt P a b` has `∑ b, d b ^ 2 = 2 * N ^ 2 + qchar u`. This sum is also the
sum of `W u w ^ 4` over `w`, divided by `|Dual|`. Each integer satisfies `z ^ 4 ≡ z ^ 2 (mod 3)`,
so `qchar_congr` holds. Condition (★) gives `qchar u = 0`, and even dimension gives `N ≡ 1`.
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

/-- **The group law in Fourier form.** The rows of the Walsh table convolve like the components
of a map: `∑ s, W u s * W u' (w + s) = |Dual| * W (u + u') w`. The proof sums `chi (s z)` over `s`,
which is `|Dual| * [z = 0]`, and `P x = P y` only for `x = y`. -/
theorem walsh_conv (P : Equiv.Perm V) (u u' w : Dual) :
    ∑ s : Dual, walsh P u s * walsh P u' (w + s) = D * walsh P (u + u') w := by
  have e : ∀ s : Dual, walsh P u s * walsh P u' (w + s) =
      ∑ x, ∑ y, chi (u x + u' y + w (P y)) * chi (s (P x + P y)) := by
    intro s
    rw [walsh, walsh, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← chi_add, ← chi_add]
    congr 1
    simp only [LinearMap.add_apply, map_add]
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_dual_chi]
  have hiff : ∀ y, P x + P y = 0 ↔ y = x := fun y => by
    rw [← two_sub_eq_add, sub_eq_zero, eq_comm]
    exact P.injective.eq_iff
  simp_rw [hiff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [LinearMap.add_apply]
  ring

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

/-- **Fourier inversion on `V`.** `Σ_u (Σ_a' f a' * chi (u a')) * chi (u a) = |Dual| * f a`. -/
lemma sum_fourier_chi (f : V → ℤ) (a : V) :
    ∑ u : Dual, (∑ a', f a' * chi (u a')) * chi (u a) = D * f a := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ a' : V, ∑ u : Dual, f a' * chi (u a') * chi (u a) =
      f a' * (if a' + a = 0 then D else 0) := by
    intro a'
    rw [← sum_dual_chi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_add, chi_add]; ring
  simp_rw [e]
  have hiff : ∀ a' : V, a' + a = 0 ↔ a' = a := fun a' => by
    rw [← two_sub_eq_add, sub_eq_zero]
  simp_rw [hiff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Rectangle sums in the Walsh basis.** For weights `f, g` on the differences,
`|Dual| ^ 2 * Σ_{a,b} f a * g b * D(a, b) = Σ_{u,v} f̂ u * ĝ v * W(u, v) ^ 2`, with
`f̂ u = Σ_a f a * chi (u a)`. With `f, g` the indicators of subgroups `L, L'`, the right side
is a sum over the annihilators: the energy of the Walsh table on a block. -/
theorem sum_ddt_walsh (P : Equiv.Perm V) (f g : V → ℤ) :
    D ^ 2 * ∑ a, ∑ b, f a * g b * (ddt P a b : ℤ) =
      ∑ u : Dual, ∑ v : Dual, (∑ a, f a * chi (u a)) * (∑ b, g b * chi (v b)) *
        walsh P u v ^ 2 := by
  -- Sum over `v` first: the Walsh square is the Fourier transform of `dsum` in the output.
  have hv : ∀ u : Dual, ∑ v : Dual, (∑ b, g b * chi (v b)) * walsh P u v ^ 2 =
      ∑ z, D * (dsum P u z * g z) := by
    intro u
    simp_rw [walsh_sq_eq_dsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc ∑ v : Dual, (∑ b, g b * chi (v b)) * (dsum P u z * chi (v z))
        = dsum P u z * ∑ v : Dual, (∑ b, g b * chi (v b)) * chi (v z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = D * (dsum P u z * g z) := by rw [sum_fourier_chi]; ring
  -- Then expand `dsum P u z = Σ_a chi (u a) * D(a, z)` and sum over `u`.
  have hu : ∀ u : Dual, ∑ v : Dual, (∑ a, f a * chi (u a)) * (∑ b, g b * chi (v b)) *
      walsh P u v ^ 2 = D * ∑ z, ∑ a, ((ddt P a z : ℤ) * g z) *
        ((∑ a', f a' * chi (u a')) * chi (u a)) := by
    intro u
    have : ∑ v : Dual, (∑ a, f a * chi (u a)) * (∑ b, g b * chi (v b)) * walsh P u v ^ 2 =
        (∑ a, f a * chi (u a)) * ∑ z, D * (dsum P u z * g z) := by
      rw [← hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    rw [this]
    generalize (∑ a, f a * chi (u a)) = F
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold dsum
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hu, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset Dual)), ← Finset.mul_sum, sum_fourier_chi]
  rw [sq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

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

/-- The integer Gram matrix on all differences is
`q * [a ≠ 0] * [c ≠ 0] + q * [a = c] + (q ^ 2 - q) * [a = 0] * [c = 0]`, plus `Δ a c` when
`a, c ≠ 0`. -/
lemma gram_int_all (P : Equiv.Perm V) (a c : V) :
    (∑ b, (ddt P a b : ℤ) * ddt P c b) =
      q * ((if a = 0 then 0 else 1) * (if c = 0 then 0 else 1)) + q * (if a = c then 1 else 0)
        + (q ^ 2 - q) * ((if a = 0 then 1 else 0) * (if c = 0 then 1 else 0))
        + (if a = 0 ∨ c = 0 then 0 else delta P a c) := by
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
    · simp only [delta, ha, hc, or_self, ite_false, mul_one, mul_zero, add_zero]
      split_ifs <;> ring

/-- The quadratic form of `Δ` at the character `chi ∘ u`, on the nonzero differences. -/
def qchar (P : Equiv.Perm V) (u : Dual) : ℤ :=
  ∑ a, ∑ c, chi (u a) * chi (u c) * (if a = 0 ∨ c = 0 then 0 else delta P a c)

/-- For `u ≠ 0`, the sum of `d b ^ 2` is `2 * N ^ 2` plus the quadratic form of `Δ` at the
character `chi ∘ u` on the nonzero differences. -/
theorem sum_dsum_sq (P : Equiv.Perm V) {u : Dual} (hu : u ≠ 0) :
    ∑ b, dsum P u b ^ 2 = 2 * q ^ 2 + qchar P u := by
  unfold qchar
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
  simp_rw [gram_int_all P, mul_add]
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

/-- Under condition (★), `Δ` is 0 on the nonzero differences. -/
lemma delta_eq_zero_of_star (P : Equiv.Perm V) (hP : Star P) {a c : V} (ha : a ≠ 0)
    (hc : c ≠ 0) : delta P a c = 0 := by
  have h := gram_int_of_star P hP ha hc
  simp only [delta, h]
  split_ifs <;> ring

/-- **Modulo 3.** For `u ≠ 0`, `2 * N ^ 2 + qchar u ≡ N (mod 3)`, for each permutation. Each
integer satisfies `z ^ 4 ≡ z ^ 2 (mod 3)`, and 3 does not divide `|Dual|`. -/
theorem qchar_congr (P : Equiv.Perm V) {u : Dual} (hu : u ≠ 0) :
    (3 : ℤ) ∣ 2 * q ^ 2 + qchar P u - q := by
  have h4 := sum_walsh_four P u
  have h2 := sum_walsh_sq P u
  rw [sum_dsum_sq P hu] at h4
  have hmod : (3 : ℤ) ∣ ∑ w : Dual, (walsh P u w ^ 4 - walsh P u w ^ 2) := by
    refine Finset.dvd_sum fun w _ => ?_
    have h3 : ((walsh P u w ^ 4 - walsh P u w ^ 2 : ℤ) : ZMod 3) = 0 := by
      push_cast
      generalize ((walsh P u w : ℤ) : ZMod 3) = t
      revert t; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3
  rw [Finset.sum_sub_distrib, h4, h2,
    show D * (2 * q ^ 2 + qchar P u) - D * q = D * (2 * q ^ 2 + qchar P u - q) by ring] at hmod
  have hD : ¬ (3 : ℤ) ∣ D := by
    intro h; apply not_three_dvd_card Dual; exact_mod_cast h
  exact (Int.prime_three.dvd_or_dvd hmod).resolve_left hD

/-- **Condition (★) forces `N ≡ 2 (mod 3)`.** Under condition (★), `qchar u = 0`, so
`qchar_congr` gives `3 ∣ N * (2 * N - 1)`, and 3 does not divide `N`. -/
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
  have hz : qchar P u = 0 := by
    unfold qchar
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · simp
    · push Not at h; rw [delta_eq_zero_of_star P hP h.1 h.2, mul_zero]
  have h := qchar_congr P hu0
  rw [hz, add_zero, show 2 * q ^ 2 - q = q * (2 * q - 1) by ring] at h
  have hq : ¬ (3 : ℤ) ∣ q := by
    intro h; apply not_three_dvd_card V; exact_mod_cast h
  have h' := (Int.prime_three.dvd_or_dvd h).resolve_left hq
  omega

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

/-! ### Anti-sparsity of `Δ` in even dimension -/

/-- The sum of `Δ` along the anti-diagonal `a + a' = c`, on the nonzero differences. -/
def antidiag (P : Equiv.Perm V) (c : V) : ℤ :=
  ∑ a, ∑ a', if a = 0 ∨ a' = 0 then 0 else if a + a' = c then delta P a a' else 0

/-- In even dimension, `N ≡ 1 (mod 3)`. -/
lemma card_zmod_three {n : ℕ} (hn : Even n) (hV : Fintype.card V = 2 ^ n) :
    ((Fintype.card V : ℤ) : ZMod 3) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [hV, ← two_mul, pow_mul]
  push_cast
  rw [show (4 : ZMod 3) = 1 by decide, one_pow]

/-- **The character test modulo 3.** In even dimension, the quadratic form of `Δ` at each
nonzero character is `-1` modulo 3. -/
theorem qchar_mod_three (P : Equiv.Perm V) {n : ℕ} (hn : Even n) (hV : Fintype.card V = 2 ^ n)
    {u : Dual} (hu : u ≠ 0) : ((qchar P u : ℤ) : ZMod 3) = -1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (qchar_congr P hu)
  push_cast at hz
  have hq : ((Fintype.card V : ℕ) : ZMod 3) = 1 := by exact_mod_cast card_zmod_three hn hV
  rw [hq] at hz
  linear_combination hz

/-- The character test at `u = 0` is 0, because the rows of `Δ` have sum 0. -/
lemma qchar_zero (P : Equiv.Perm V) : qchar P 0 = 0 := by
  unfold qchar
  refine Finset.sum_eq_zero fun a _ => ?_
  have hc1 : ∀ x : V, chi ((0 : Dual) x) = 1 := fun x => by simp [chi]
  simp only [hc1, one_mul]
  by_cases ha : a = 0
  · simp [ha]
  · trans ∑ c ∈ univ.erase 0, delta P a c
    · rw [← Finset.sum_erase (s := univ) (a := 0)
        (f := fun c => if a = 0 ∨ c = 0 then 0 else delta P a c) (by simp)]
      exact Finset.sum_congr rfl fun c hc => by simp [ha, Finset.ne_of_mem_erase hc]
    · exact sum_delta P ha

/-- **Fourier inversion.** The sum of `chi (u c) * qchar u` over all `u` is `|Dual|` times the
anti-diagonal sum at `c`. -/
lemma sum_chi_qchar (P : Equiv.Perm V) (c : V) :
    ∑ u : Dual, chi (u c) * qchar P u = D * antidiag P c := by
  simp only [qchar, antidiag, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have e : ∀ u : Dual, chi (u c) * (chi (u a) * chi (u a') *
      (if a = 0 ∨ a' = 0 then 0 else delta P a a')) =
      chi (u (a + a' + c)) * (if a = 0 ∨ a' = 0 then 0 else delta P a a') := by
    intro u; rw [map_add, map_add, chi_add, chi_add]; ring
  simp_rw [e, ← Finset.sum_mul, sum_dual_chi]
  have hiff : a + a' + c = 0 ↔ a + a' = c := by
    rw [← two_sub_eq_add, sub_eq_zero]
  by_cases h0 : a = 0 ∨ a' = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hc : a + a' = c
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]; ring

/-- **Anti-sparsity in even dimension.** Let `N = 2 ^ n` with `n ≥ 2` even. For each `c ≠ 0`, the
sum of `Δ a a'` over the nonzero pairs with `a + a' = c` is not a multiple of 3. So it is not 0. -/
theorem antidiag_not_dvd (P : Equiv.Perm V) {n : ℕ} (hn : Even n) (hV : Fintype.card V = 2 ^ n)
    {c : V} (hc : c ≠ 0) : ¬ (3 : ℤ) ∣ antidiag P c := by
  intro h3
  have hF : ((∑ u : Dual, chi (u c) * qchar P u : ℤ) : ZMod 3) =
      ((D * antidiag P c : ℤ) : ZMod 3) := by rw [sum_chi_qchar]
  have hterm : ∀ u : Dual, ((chi (u c) * qchar P u : ℤ) : ZMod 3) =
      -((chi (u c) : ℤ) : ZMod 3) + (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [qchar_zero, chi]
    · push_cast; rw [qchar_mod_three P hn hV hu, ite_eq_right hu]; ring
  have hsum : ∑ u : Dual, ((chi (u c) : ℤ) : ZMod 3) = 0 := by
    rw [← Int.cast_sum, sum_dual_chi, ite_eq_right hc, Int.cast_zero]
  rw [Int.cast_sum, Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hF
  have he : ((antidiag P c : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3
  rw [Int.cast_mul, he, mul_zero] at hF
  norm_num at hF

/-- In even dimension, each anti-diagonal `a + a' = c` with `c ≠ 0` has a nonzero entry of `Δ`. -/
theorem exists_delta_antidiag (P : Equiv.Perm V) {n : ℕ} (hn : Even n)
    (hV : Fintype.card V = 2 ^ n) {c : V} (hc : c ≠ 0) :
    ∃ a a', a ≠ 0 ∧ a' ≠ 0 ∧ a + a' = c ∧ delta P a a' ≠ 0 := by
  have hne : antidiag P c ≠ 0 := fun h => antidiag_not_dvd P hn hV hc (h ▸ dvd_zero 3)
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨a', -, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  by_cases h0 : a = 0 ∨ a' = 0
  · rw [ite_eq_left h0] at ha'; exact absurd rfl ha'
  · rw [ite_eq_right h0] at ha'
    push Not at h0
    by_cases hs : a + a' = c
    · rw [ite_eq_left hs] at ha'; exact ⟨a, a', h0.1, h0.2, hs, ha'⟩
    · rw [ite_eq_right hs] at ha'; exact absurd rfl ha'

end KeyAlternating
