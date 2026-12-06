import KeyAlternating.Optimal

/-!
# The optimum of condition (★) is isolated

This file shows that a permutation without condition (★) has a strictly larger one-step factor.
It also computes the excess of the difference chain exactly under condition (★). The comparison
in `Reversal.lean` uses both results.

## Main definitions

* `APN`: each entry of the difference table at a nonzero input difference is at most 2.

## Main results

* `even_ddt`: each entry of the difference table at a nonzero input difference is even.
* `gap`: for `4 ∣ N`, a permutation without condition (★) does not contract by less than
  `1 / N + 4 / N ^ 2`.
* `excess_eq_of_star`: under condition (★), the excess after `r` steps is exactly
  `(N - 2) / N ^ r` from each nonzero start.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℝ)

/-- A permutation is APN when each entry of its difference table at a nonzero input difference
is at most 2. -/
def APN (P : Equiv.Perm V) : Prop := ∀ a : V, a ≠ 0 → ∀ b, ddt P a b ≤ 2

/-- Each entry of the difference table at a nonzero input difference is even. The map
`u ↦ u + a` pairs the solutions and has no fixed point. -/
lemma even_ddt (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) (b : V) : Even (ddt P a b) := by
  have h : (ddt P a b : ZMod 2) = 0 := by
    rw [ddt, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun u _ => u + a) ?_ ?_ ?_ ?_
    · intro u _; simp only [Nat.cast_one]; decide
    · intro u _ _ h; apply ha
      have := congrArg (· - u) h
      simpa using this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ddt_pair P hu
    · intro u _
      rw [add_assoc, two_add_self, add_zero]
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-- The Gram matrix is symmetric. -/
lemma gram_comm (P : Equiv.Perm V) (a a' : V) : gram P a a' = gram P a' a := by
  simp only [gram]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The Gram matrix in terms of the difference table. -/
lemma gram_eq_ddt (P : Equiv.Perm V) (a a' : V) :
    gram P a a' = (∑ b, (ddt P a b : ℝ) * ddt P a' b) / N ^ 2 := by
  simp_rw [gram, kernel_eq, div_mul_div_comm, ← Finset.sum_div, sq]

/-- A test with `δ a - unifNZ`: if one step contracts by `c`, then
`gram a a - 1 / (N - 1) ≤ c * (1 - 1 / (N - 1))`. -/
lemma gram_diag_le (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    {a : V} (ha : a ≠ 0) : gram P a a - 1 / (N - 1) ≤ c * (1 - 1 / (N - 1)) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < N := by linarith
  set δ : V → ℝ := fun b => if a = b then 1 else 0
  set h : V → ℝ := fun b => δ b - unifNZ V b
  have hδ0 : δ 0 = 0 := by simp [δ, ha]
  have hδ1 : ∑ b, δ b = 1 := by simp [δ]
  have hU1 : ∑ b, unifNZ V b = 1 := by
    have hN1' : N - 1 ≠ 0 := by linarith
    have : ∑ b : V, unifNZ V b = (N - 1) * (1 / (N - 1)) := by
      simp only [unifNZ, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul]
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [this]; field_simp
  have h0 : h 0 = 0 := by simp [h, hδ0, unifNZ]
  have hsum : ∑ b, h b = 0 := by simp [h, Finset.sum_sub_distrib, hδ1, hU1]
  have hstep : ∀ b, ∑ x, h x * kernel P x b = kernel P a b - unifNZ V b := by
    intro b
    simp only [h, sub_mul, Finset.sum_sub_distrib, unifNZ_stationary]
    simp [δ]
  have hK := hc h h0 hsum
  simp_rw [hstep] at hK
  rw [sum_sq_sub_unifNZ (kernel P a) (kernel_zero_right P ha) (sum_law _) hN1] at hK
  have hnorm : ∑ b, h b ^ 2 = 1 - 1 / (N - 1) := by
    have := sum_sq_sub_unifNZ δ hδ0 hδ1 hN1
    simp only [h]
    rw [this]
    simp [coll, δ, apply_ite (· ^ 2 : ℝ → ℝ)]
  rw [hnorm] at hK
  have hcoll : coll (kernel P a) = gram P a a := by simp [coll, gram, sq]
  rwa [hcoll] at hK

/-- If some entry of the row `a` is at least 4, then `gram a a ≥ (2 N + 8) / N ^ 2`. -/
lemma gram_diag_ge_of_four (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) {b₀ : V}
    (hb₀ : 4 ≤ ddt P a b₀) : (2 * N + 8) / N ^ 2 ≤ gram P a a := by
  have hpos := card_pos (G := V)
  have hsq : ∀ b, 2 * (ddt P a b : ℝ) ≤ (ddt P a b : ℝ) * ddt P a b := by
    intro b
    have h1 := ddt_ne_one P ha b
    rcases Nat.lt_or_ge (ddt P a b) 2 with h | h
    · interval_cases (ddt P a b) <;> simp_all
    · have : (2 : ℝ) ≤ ddt P a b := by exact_mod_cast h
      nlinarith
  have h4 : 2 * (ddt P a b₀ : ℝ) + 8 ≤ (ddt P a b₀ : ℝ) * ddt P a b₀ := by
    have : (4 : ℝ) ≤ ddt P a b₀ := by exact_mod_cast hb₀
    nlinarith
  have hrow : ∑ b, (ddt P a b : ℝ) = N := by exact_mod_cast sum_ddt_right P a
  have hsum : ∑ b, 2 * (ddt P a b : ℝ) + 8 ≤ ∑ b, (ddt P a b : ℝ) * ddt P a b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
      ← Finset.add_sum_erase _ (fun b => (ddt P a b : ℝ) * ddt P a b) (Finset.mem_univ b₀)]
    have := Finset.sum_le_sum fun b (_ : b ∈ univ.erase b₀) => hsq b
    linarith
  rw [← Finset.mul_sum, hrow] at hsum
  rw [gram_eq_ddt, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For an APN permutation, the diagonal of the Gram matrix at a nonzero difference is
exactly `2 / N`. -/
lemma gram_diag_of_apn (P : Equiv.Perm V) (hP : APN P) {a : V} (ha : a ≠ 0) :
    gram P a a = 2 / N := by
  have hpos := card_pos (G := V)
  have hsq : ∀ b, (ddt P a b : ℝ) * ddt P a b = 2 * ddt P a b := by
    intro b
    have h1 := ddt_ne_one P ha b
    have h2 := hP a ha b
    interval_cases (ddt P a b) <;> simp_all
  have hrow : ∑ b, (ddt P a b : ℝ) = N := by exact_mod_cast sum_ddt_right P a
  rw [gram_eq_ddt]
  simp_rw [hsq, ← Finset.mul_sum, hrow]
  field_simp

/-- **Gap.** Let `4 ∣ N`. If one step contracts by `c` and the permutation does not satisfy
condition (★), then `1 / N + 4 / N ^ 2 ≤ c`. So the optimum `1 / N` of `Optimal.lean` is
isolated. -/
theorem gap (P : Equiv.Perm V) (h4 : 4 ∣ Fintype.card V) (hN : 4 ≤ Fintype.card V)
    (hns : ¬ Star P) {c : ℝ} (hc : Contracts P c) : 1 / N + 4 / N ^ 2 ≤ c := by
  have hpos := card_pos (G := V)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (0 : ℝ) < N - 1 := by linarith
  by_cases hapn : APN P
  · -- An APN permutation without (★) has a large entry of the Gram matrix off the diagonal.
    simp only [Star, not_forall, not_le] at hns
    obtain ⟨a, a', ha, ha', hgt⟩ := hns
    have hne : a ≠ a' := by
      rintro rfl
      have := gram_diag_of_apn P hapn ha
      rw [gram_eq_ddt, div_eq_div_iff (by positivity) (by positivity)] at this
      have h' : ((∑ b, ddt P a b * ddt P a b : ℕ) : ℝ) * N = 2 * N ^ 2 := by
        push_cast; linarith
      have h'' : (∑ b, ddt P a b * ddt P a b : ℕ) = 2 * Fintype.card V := by
        have : ((∑ b, ddt P a b * ddt P a b : ℕ) : ℝ) = ((2 * Fintype.card V : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact_mod_cast this
      rw [ite_eq_left rfl] at hgt
      omega
    rw [ite_eq_right hne] at hgt
    -- The sum is a multiple of 4, like `N`, so it is at least `N + 4`.
    have hdvd : 4 ∣ ∑ b, ddt P a b * ddt P a' b := by
      refine Finset.dvd_sum fun b _ => ?_
      obtain ⟨x, hx⟩ := even_ddt P ha b
      obtain ⟨y, hy⟩ := even_ddt P ha' b
      exact ⟨x * y, by rw [hx, hy]; ring⟩
    have hge : Fintype.card V + 4 ≤ ∑ b, ddt P a b * ddt P a' b := by
      obtain ⟨u, hu⟩ := hdvd
      obtain ⟨w, hw⟩ := h4
      omega
    have hoff : (N + 4) / N ^ 2 ≤ gram P a a' := by
      rw [gram_eq_ddt]
      gcongr
      exact_mod_cast hge
    have hdiag := gram_diag_of_apn P hapn ha
    have hdiag' := gram_diag_of_apn P hapn ha'
    -- Test with `δ a + δ a' - t` on the nonzero differences, for `t = 2 / (N - 1)`.
    set t : ℝ := 2 / (N - 1)
    set ind : V → ℝ := fun y => if y = 0 then 0 else 1
    set h : V → ℝ := fun y => (if a = y then 1 else 0) + (if a' = y then 1 else 0) - t * ind y
    have hind : ∑ y, ind y = N - 1 := by
      simp only [ind, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [Nat.cast_sub Fintype.card_pos]
    have ht : t * (N - 1) = 2 := by simp only [t]; field_simp
    have h0 : h 0 = 0 := by simp [h, ind, ha, ha']
    have hsum : ∑ y, h y = 0 := by
      simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hind,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ht]
      norm_num
    -- The sum of a row of the Gram matrix against `ind` is 1 at a nonzero row.
    have hrowind : ∀ x : V, x ≠ 0 → ∑ y, ind y * gram P x y = 1 := by
      intro x hx
      rw [← sum_gram_nonzero P hx, ← Finset.sum_filter_add_sum_filter_not univ (· = (0 : V))]
      have : univ.filter (fun y : V => ¬ y = 0) = univ.erase 0 := by ext y; simp
      rw [this, Finset.sum_eq_zero (fun y hy => by simp [ind, (Finset.mem_filter.mp hy).2])]
      simp only [zero_add]
      exact Finset.sum_congr rfl fun y hy => by simp [ind, Finset.ne_of_mem_erase hy]
    have hinner : ∀ x : V, x ≠ 0 →
        ∑ y, h y * gram P x y = gram P x a + gram P x a' - t := by
      intro x hx
      simp only [h, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc,
        ← Finset.mul_sum, hrowind x hx, mul_one]
    have hquad : ∑ x, ∑ y, h x * h y * gram P x y =
        gram P a a + gram P a' a' + 2 * gram P a a' - 2 * t := by
      have : ∀ x, ∑ y, h x * h y * gram P x y = h x * (gram P x a + gram P x a' - t) := by
        intro x
        by_cases hx : x = 0
        · simp [hx, h0]
        · rw [← hinner x hx, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [this]
      -- Expand `h x` and use the symmetry and the row sums of the Gram matrix.
      have hcol : ∀ z : V, z ≠ 0 → ∑ x, ind x * gram P x z = 1 := by
        intro z hz
        rw [← hrowind z hz]
        exact Finset.sum_congr rfl fun x _ => by rw [gram_comm]
      simp only [h, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, mul_add,
        mul_assoc, ← Finset.mul_sum, hcol a ha, hcol a' ha']
      rw [gram_comm P a' a]
      have hs : ∑ i, ind i * t = 2 := by rw [← Finset.sum_mul, hind, mul_comm, ht]
      rw [hs]; ring
    have hnorm : ∑ y, h y ^ 2 = 2 - 2 * t := by
      have : ∀ y, h y ^ 2 = (if a = y then 1 else 0) + (if a' = y then 1 else 0)
          - 2 * t * ((if a = y then 1 else 0) + (if a' = y then 1 else 0)) + t ^ 2 * ind y := by
        intro y
        by_cases hy : y = 0
        · simp [h, hy, ind, ha, ha']
        · by_cases hay : a = y <;> by_cases hay' : a' = y <;>
            simp_all [h, ind] <;> ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hind]
      nlinarith [ht]
    have hK := hc h h0 hsum
    rw [sum_sq_step, hquad, hnorm, hdiag, hdiag'] at hK
    have hpos2 : 0 < 2 - 2 * t := by
      have : t ≤ 2 / 3 := by
        simp only [t]; rw [div_le_div_iff₀ hm (by norm_num)]; linarith
      linarith
    -- Now `4 / N + 2 (N + 4) / N ^ 2 - 2 t ≤ c (2 - 2 t)`.
    have key : (1 / N + 4 / N ^ 2) * (2 - 2 * t) ≤ 4 / N + 2 * ((N + 4) / N ^ 2) - 2 * t := by
      have e1 : t * (1 - 1 / N) = 2 / N := by
        simp only [t]; field_simp
      have : (1 / N + 4 / N ^ 2) * (2 - 2 * t) =
          4 / N + 2 * ((N + 4) / N ^ 2) - 2 * t - 8 * t / N ^ 2 := by
        field_simp
        nlinarith [e1]
      rw [this]
      have : 0 ≤ 8 * t / N ^ 2 := by positivity
      linarith
    have : (1 / N + 4 / N ^ 2) * (2 - 2 * t) ≤ c * (2 - 2 * t) := by
      have h44 : (4 : ℝ) / N = 2 / N + 2 / N := by ring
      calc (1 / N + 4 / N ^ 2) * (2 - 2 * t) ≤ 4 / N + 2 * ((N + 4) / N ^ 2) - 2 * t := key
        _ ≤ 2 / N + 2 / N + 2 * gram P a a' - 2 * t := by linarith
        _ ≤ c * (2 - 2 * t) := hK
    exact le_of_mul_le_mul_right this hpos2
  · -- A permutation that is not APN has an entry of at least 4.
    simp only [APN, not_forall, not_le] at hapn
    obtain ⟨a, ha, b₀, hb₀⟩ := hapn
    have h4' : 4 ≤ ddt P a b₀ := by
      obtain ⟨x, hx⟩ := even_ddt P ha b₀
      omega
    have hg := gram_diag_ge_of_four P ha h4'
    have hd := gram_diag_le P (by omega) hc ha
    have hpos1 : 0 < 1 - 1 / (N - 1) := by
      rw [sub_pos, div_lt_one hm]; linarith
    have key : (1 / N + 4 / N ^ 2) * (1 - 1 / (N - 1)) ≤ (2 * N + 8) / N ^ 2 - 1 / (N - 1) := by
      rw [← sub_nonneg]
      have : (2 * N + 8) / N ^ 2 - 1 / (N - 1) - (1 / N + 4 / N ^ 2) * (1 - 1 / (N - 1)) =
          4 / (N ^ 2 * (N - 1)) * N := by
        field_simp; ring
      rw [this]; positivity
    exact le_of_mul_le_mul_right (by linarith) hpos1

/-- Under condition (★), one step changes the collision probability of a distribution on the
nonzero differences to exactly `(1 + coll μ) / N`. -/
lemma coll_step_eq_of_star (P : Equiv.Perm V) (hP : Star P) (μ : V → ℝ) (h0 : μ 0 = 0)
    (h1 : ∑ a, μ a = 1) :
    coll (fun c => ∑ a, μ a * kernel P a c) = (1 + coll μ) / N := by
  unfold coll
  rw [sum_sq_step]
  have hterm : ∀ a a', μ a * μ a' * gram P a a' =
      μ a * μ a' * (1 / N + 1 / N * (if a = a' then 1 else 0)) := by
    intro a a'
    by_cases ha : a = 0
    · simp [ha, h0]
    by_cases ha' : a' = 0
    · simp [ha', h0]
    rw [gram_eq_of_star P hP ha ha']
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Finset.mul_sum, h1]
  have : ∑ a, μ a * μ a = ∑ a, μ a ^ 2 := Finset.sum_congr rfl fun a _ => (sq _).symm
  rw [this]; simp only [mul_one, h1]; ring

/-- Under condition (★), the excess of the difference chain after `r` steps is exactly
`(N - 2) / N ^ r` from each nonzero start. -/
theorem excess_eq_of_star (P : Equiv.Perm V) (hP : Star P) (r : ℕ) {a : V} (ha : a ≠ 0) :
    (N - 1) * coll (diffLaw P r a) - 1 = (N - 2) / N ^ r := by
  have hpos := card_pos (G := V)
  induction r with
  | zero =>
    have : coll (diffLaw P 0 a) = 1 := by
      simp [coll, diffLaw, apply_ite (· ^ 2 : ℝ → ℝ)]
    rw [this, pow_zero, div_one]; ring
  | succ r ih =>
    have hstep := coll_step_eq_of_star P hP (diffLaw P r a) (diffLaw_zero_of_ne P r ha)
      (sum_diffLaw P r a)
    have heq : (fun c => ∑ b, diffLaw P r a b * kernel P b c) = diffLaw P (r + 1) a := rfl
    rw [heq] at hstep
    rw [hstep, pow_succ]
    have : coll (diffLaw P r a) = ((N - 2) / N ^ r + 1) / (N - 1) := by
      have hm : N - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by
          have := Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
          exact_mod_cast this
        linarith
      rw [eq_div_iff hm]; linarith [ih]
    rw [this]
    have hm : N - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by
        have := Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
        exact_mod_cast this
      linarith
    field_simp
    ring

end KeyAlternating
