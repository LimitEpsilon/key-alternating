import KeyAlternating.Radius
import KeyAlternating.InversePair

/-!
# The decay rate of Frobenius-commuting permutations in even dimension

The subfield determines a test for the statistical distance. Equality in the bound
on the one-step factor makes the centered test an eigenvector of the kernel.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]

/-- A test that attains the one-step bound gives an eigenvector. -/
lemma saturated_test (P : Equiv.Perm V) {q : ℝ} (hq : 0 < q) (hc : Contracts P (q ^ 2))
    (f g : V → ℝ) (g0 : g 0 = 0) (gs : ∑ a, g a = 0)
    (hg : ∀ a, ∑ b, kernel P a b * f b = g a)
    (ht : q * ∑ a, f a ^ 2 ≤ ∑ a, g a * f a) : ∀ a, g a = q * f a := by
  let w b := ∑ a, g a * kernel P a b
  have e : ∑ b, w b * f b = ∑ a, g a ^ 2 := by
    simp only [w, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, hg, sq]
  have norm : ∑ a, g a ^ 2 ≤ q ^ 2 * ∑ a, f a ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ w f
    rw [e] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (hc g g0 gs)
      (sum_nonneg fun a _ => sq_nonneg _))
    by_cases h0 : ∑ a, g a ^ 2 = 0
    · rw [h0]; positivity
    exact le_of_mul_le_mul_left (by nlinarith only [h'])
      (lt_of_le_of_ne (sum_nonneg fun a _ => sq_nonneg _) (Ne.symm h0))
  have zero : ∑ a, (g a - q * f a) ^ 2 = 0 := by
    apply le_antisymm _ (by positivity)
    have eq (a : V) : (g a - q * f a) ^ 2 =
        g a ^ 2 - 2 * q * (g a * f a) + q ^ 2 * f a ^ 2 := by ring
    simp only [eq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    nlinarith only [norm, mul_le_mul_of_nonneg_left ht hq.le]
  intro a
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp zero a (mem_univ _)))

/-- When the centered indicator saturates the contraction bound, the test
gives a lower bound from every nonzero start, inside or outside the event. -/
theorem test_lower_all (P : Equiv.Perm V) (S : Finset V) {p q : ℝ} (hq : 0 < q)
    (hc : Contracts P (q ^ 2)) (hN : 1 < (Fintype.card V : ℝ))
    (mean : ∑ b, unifNZ V b * (if b ∈ S then 1 else 0) = p)
    (hrow : ∀ a ∈ S, a ≠ 0 →
      q * (1-p) + p ≤ ∑ b, kernel P a b * (if b ∈ S then 1 else 0))
    {a : V} (ha : a ≠ 0) (k : ℕ) :
    |(if a ∈ S then 1 else 0) - p| * q ^ k ≤ tv (diffLaw P k a) (unifNZ V) := by
  let t (b : V) : ℝ := if b ∈ S then 1 else 0
  let f (b : V) := if b = 0 then 0 else t b - p
  let g (x : V) := ∑ b, kernel P x b * f b
  have g0 : g 0 = 0 := by
    rw [show g 0 = _ from sum_law_mul (fun z => P (z + 0) - P z) f]
    simp [f]
  have center (μ : V → ℝ) (h0 : μ 0 = 0) (hs : ∑ b, μ b = 1) :
      ∑ b, μ b * f b = ∑ b, μ b * t b - p := by
    have e (b : V) : μ b * f b = μ b * t b - μ b * p := by
      by_cases hb : b = 0 <;> simp [f, hb, h0, mul_sub]
    simp only [e, sum_sub_distrib, ← sum_mul, hs, one_mul]
  have fs : ∑ b, f b = 0 := by
    have h := center (unifNZ V) (by simp [unifNZ]) (sum_uniform hN)
    rw [show ∑ b, unifNZ V b * t b = p from mean, sub_self] at h
    have e (b : V) : unifNZ V b * f b = f b / ((Fintype.card V : ℝ) - 1) := by
      by_cases hb : b = 0 <;> simp [unifNZ, hb, f, div_eq_mul_inv, mul_comm]
    simp only [e, ← sum_div] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by linarith)
  have gs : ∑ x, g x = 0 := by
    unfold g
    rw [sum_comm]
    simp only [← sum_mul, sum_kernel_left, one_mul, fs]
  have dot (v : V → ℝ) (h0 : v 0 = 0) (hs : ∑ b, v b = 0) :
      ∑ b, v b * f b = ∑ b ∈ S.erase 0, v b := by
    have e (b : V) : v b * f b = (if b ∈ S then v b else 0) - v b * p := by
      by_cases hb : b = 0 <;> simp [f, t, hb, h0, mul_sub, mul_ite]
    simp only [e, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero, sum_ite_mem,
      univ_inter, sum_erase _ h0]
  have ht : q * ∑ b, f b ^ 2 ≤ ∑ b, g b * f b := by
    simp only [sq, dot f (by simp [f]) fs, dot g g0 gs, mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hx0, hxs⟩ := mem_erase.mp hx
    change q * f x ≤ ∑ b, kernel P x b * f b
    rw [center _ (kernel_zero_right P hx0) (sum_law _), le_sub_iff_add_le]
    simpa [f, t, hx0, hxs] using hrow x hxs hx0
  have eig := saturated_test P hq hc f g g0 gs (fun _ => rfl) ht
  have eval (i : ℕ) : ∑ b, diffLaw P i a b * f b = (t a - p) * q ^ i := by
    induction i with
    | zero => simp [diffLaw, ite_mul]; simp [f, ha]
    | succ i ih =>
      simp only [diffLaw, sum_mul, mul_assoc]
      rw [sum_comm]
      have step (x : V) : ∑ b, kernel P x b * f b = q * f x := eig x
      simp only [← mul_sum, step]
      simp_rw [mul_left_comm (diffLaw P i a _) q, ← mul_sum, ih, pow_succ]
      ring
  let μ := diffLaw P k a
  have hs : ∑ b, (μ b - unifNZ V b) = 0 := by
    rw [sum_sub_distrib, sum_diffLaw, sum_uniform hN, sub_self]
  change |t a - p| * q ^ k ≤ _
  rw [← abs_of_pos (pow_pos hq k), ← abs_mul, ← eval,
    center _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P _ a), ← mean]
  change |(∑ b, μ b * t b) - ∑ b, unifNZ V b * t b| ≤ _
  rw [← sum_sub_distrib, tv]
  have point (b : V) :
      |2 * (μ b * t b - unifNZ V b * t b) - (μ b - unifNZ V b)| = |μ b - unifNZ V b| := by
    unfold t
    split_ifs
    · simp only [mul_one, two_mul, add_sub_cancel_right]
    · simp only [mul_zero, sub_self, zero_sub, abs_neg]
  have e := abs_sum_le_sum_abs
    (fun b => 2 * (μ b * t b - unifNZ V b * t b) - (μ b - unifNZ V b)) univ
  rw [sum_sub_distrib, ← mul_sum, hs, sub_zero, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
  simp only [point] at e
  change _ ≤ 1 / 2 * ∑ b, |μ b - unifNZ V b|
  linarith

/-- On the event, the centered test takes the value 1−p. -/
theorem test_lower (P : Equiv.Perm V) (S : Finset V) {p q : ℝ} (hq : 0 < q)
    (hc : Contracts P (q ^ 2)) (hN : 1 < (Fintype.card V : ℝ))
    (mean : ∑ b, unifNZ V b * (if b ∈ S then 1 else 0) = p)
    (hrow : ∀ a ∈ S, a ≠ 0 →
      q * (1-p) + p ≤ ∑ b, kernel P a b * (if b ∈ S then 1 else 0))
    {a : V} (ha : a ≠ 0) (has : a ∈ S) (k : ℕ) :
    (1-p) * q ^ k ≤ tv (diffLaw P k a) (unifNZ V) := by
  have h := test_lower_all P S hq hc hN mean hrow ha k
  rw [ite_eq_left has] at h
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hq.le k)).trans h

/-- A one-step factor bounds the decay rate. -/
theorem rate_le_of_contracts (P : Equiv.Perm V) {q : ℝ} (hq : 0 ≤ q)
    (hc : Contracts P (q ^ 2)) (hN : 2 < (Fintype.card V : ℝ)) : rate P ≤ q := by
  let N := (Fintype.card V : ℝ)
  have hn : 0 < N - 2 := by unfold N; linarith
  apply rate_le P (A := Real.sqrt (N-2) / 2) (by positivity) hq
  intro k _ a ha
  have h := (tv_sq_le_coll _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P _ a)
    (by linarith)).trans (contracts_excess P hc (sq_nonneg _) k ha)
  rw [← pow_mul, mul_comm 2 k, pow_mul] at h
  have e : (2 * tv (diffLaw P k a) (unifNZ V)) ^ 2 ≤ (Real.sqrt (N-2) * q ^ k) ^ 2 := by
    rw [mul_pow (Real.sqrt _), Real.sq_sqrt hn.le]
    exact h
  linarith [le_of_sq_le_sq e (by positivity)]

/-- The decay rate under condition (★) equals the reciprocal square root of the group size. -/
theorem rate_star (P : Equiv.Perm V) (h : Star P) (hN : 2 < (Fintype.card V : ℝ)) :
    rate P = 1 / Real.sqrt (Fintype.card V) := by
  let N := (Fintype.card V : ℝ)
  have hn : 0 < N - 2 := by unfold N; linarith
  have hn' : 0 < N - 1 := by unfold N; linarith
  have eq : (1 / Real.sqrt N) ^ 2 = 1 / N := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  apply le_antisymm
  · exact rate_le_of_contracts P (by positivity) (by rw [eq]; exact contracts_of_star P h) hN
  have : Nontrivial V := ⟨Fintype.one_lt_card_iff.mp (by
    exact_mod_cast (show (1:ℝ) < Fintype.card V by linarith))⟩
  obtain ⟨a,ha⟩ := exists_ne (0:V)
  apply le_rate P (A := Real.sqrt ((N-2)/(2*(N-1)))) (by positivity) (by positivity) ha
  intro k
  apply le_of_sq_le_sq _ (tv_nonneg _ _)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul, eq,
    div_pow, one_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [mul_one_div, mul_comm _ (2 * (N - 1))]
  exact star_tv_lower P h k ha

namespace Even

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]

/-- A change of scale preserves the statistical distance for a power permutation. -/
lemma power_tv (P : Equiv.Perm K) {d : ℕ} (hd : ∀ x, P x = x ^ d)
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    tv (diffLaw P k a) (unifNZ K) = tv (diffLaw P k 1) (unifNZ K) := by
  have scale (c : K) (hc : c ≠ 0) (x y : K) :
      kernel P (c*x) (c^d*y) = kernel P x y := by
    unfold kernel law
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc)]
    simp only [Equiv.mulLeft₀_apply, hd, ← mul_add, mul_pow, ← mul_sub,
      mul_right_inj' (pow_ne_zero d hc)]
  have e : ∃ c : K, c ≠ 0 ∧ ∀ b, diffLaw P k a (c*b) = diffLaw P k 1 b := by
    induction k with
    | zero =>
      refine ⟨a, ha, fun b => ?_⟩
      simp [diffLaw, show a = a*b ↔ 1 = b by
        simpa only [mul_one] using (mul_right_inj' ha (b := 1) (c := b))]
    | succ k ih =>
      obtain ⟨c,hc,h⟩ := ih
      refine ⟨c^d, pow_ne_zero d hc, fun b => ?_⟩
      rw [diffLaw, diffLaw, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)]
      simp only [Equiv.mulLeft₀_apply, h, scale c hc]
  obtain ⟨c,hc,h⟩ := e
  unfold tv
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc)]
  simp [h, unifNZ, hc]

/-- The subfield test distinguishes starts inside the subfield from starts outside it. -/
theorem frob_tv_test {m : ℕ} (hK : Fintype.card K = 2 ^ (2*m)) (hm : 1 ≤ m)
    (P : Equiv.Perm K) (hP : ∀ x, P (x ^ 2 ^ m) = P x ^ 2 ^ m)
    (hc : Contracts P ((((2 : ℝ)^m + 2) / Fintype.card K) ^ 2))
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    |(if a ∈ fix m then 1 else 0) - 1 / ((2 : ℝ)^m + 1)| *
      (((2 : ℝ)^m + 2) / Fintype.card K) ^ k ≤
      tv (diffLaw P k a) (unifNZ K) := by
  have hr : 1 < (2 : ℝ)^m := one_lt_pow₀ (by norm_num) (by omega)
  have hn : (Fintype.card K : ℝ) = ((2 : ℝ)^m)^2 := by rw [hK, pow_mul']; push_cast; rfl
  have hN : 1 < (Fintype.card K : ℝ) := by rw [hn]; nlinarith
  refine test_lower_all P (fix m) (by positivity) hc hN ?_ ?_ ha k
  · simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [← sum_erase (a := 0) _ (by simp [unifNZ])]
    rw [sum_congr rfl (fun x hx => show unifNZ K x = 1 / ((Fintype.card K : ℝ)-1)
      from ite_eq_right (ne_of_mem_erase hx)), sum_const, nsmul_eq_mul,
      card_erase_of_mem zero_mem_fix, (card_fix_and_fiber hK).1, Nat.cast_sub (show 1 ≤ (2:ℕ)^m from Nat.one_le_two_pow)]
    push_cast
    rw [hn, show ((2 : ℝ)^m)^2 - 1 = (2^m-1)*(2^m+1) by ring]
    have : 0 < (2 : ℝ)^m - 1 := by linarith
    field_simp
  · intro x hx hx0
    have count := count_ge hK P hP hx hx0
    unfold kernel
    rw [sum_law_mul, sum_boole]
    have lower : (2 : ℝ) * 2^m ≤ #{z | P (z+x) - P z ∈ fix m} := by exact_mod_cast count
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right lower (by positivity))
    rw [hn]
    field_simp
    ring

/-- Every permutation commuting with the subfield Frobenius and attaining
its norm bound has a common distance lower bound from all nonzero starts. -/
theorem frob_tv_lower {m : ℕ} (hK : Fintype.card K = 2 ^ (2*m)) (hm : 1 ≤ m)
    (P : Equiv.Perm K) (hP : ∀ x, P (x ^ 2 ^ m) = P x ^ 2 ^ m)
    (hc : Contracts P ((((2 : ℝ)^m + 2) / Fintype.card K) ^ 2))
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    (((2 : ℝ)^m + 2) / Fintype.card K) ^ k / (2^m + 1) ≤
      tv (diffLaw P k a) (unifNZ K) := by
  have hr : 1 < (2 : ℝ)^m := one_lt_pow₀ (by norm_num) (by omega)
  refine le_trans ?_ (frob_tv_test hK hm P hP hc ha k)
  rw [← mul_one_div, mul_comm (_ ^ k)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split_ifs
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
    linarith
  · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]

/-- Every minimizing power has a lower bound on the statistical distance from each start. -/
theorem power_tv_lower {m : ℕ} (hK : Fintype.card K = 2 ^ (2*m)) (hm : 1 ≤ m)
    (P : Equiv.Perm K) {d : ℕ} (hd : ∀ x, P x = x ^ d)
    (hc : Contracts P ((((2 : ℝ)^m + 2) / Fintype.card K) ^ 2))
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    (1 - 1 / ((2 : ℝ)^m + 1)) * (((2 : ℝ)^m + 2) / Fintype.card K) ^ k ≤
      tv (diffLaw P k a) (unifNZ K) := by
  rw [power_tv P hd ha]
  have h := frob_tv_test hK hm P (fun y => by rw [hd, hd]; ring) hc one_ne_zero k
  rw [ite_eq_left (show (1 : K) ∈ fix m from mem_fix.mpr (by simp))] at h
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans h

/-- For a commuting permutation saturating the Frobenius bound, the rate
equals the one-step norm. -/
theorem frob_rate {m : ℕ} (hK : Fintype.card K = 2 ^ (2*m)) (hm : 1 ≤ m)
    (P : Equiv.Perm K) (hP : ∀ x, P (x ^ 2 ^ m) = P x ^ 2 ^ m)
    (hc : Contracts P ((((2 : ℝ)^m + 2) / Fintype.card K) ^ 2)) :
    rate P = ((2 : ℝ)^m + 2) / Fintype.card K := by
  have hN : (2 : ℝ) < Fintype.card K := by
    rw [hK]
    exact_mod_cast (show 2 < (2:ℕ)^(2*m) from
      lt_of_lt_of_le (by decide : 2 < (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) (by omega)))
  apply le_antisymm (rate_le_of_contracts P (by positivity) hc hN)
  apply le_rate P (A := 1 / (2^m + 1)) (by positivity) (by positivity) one_ne_zero
  intro k
  rw [div_mul_eq_mul_div, one_mul]
  exact frob_tv_lower hK hm P hP hc one_ne_zero k

/-- A minimizing power in even dimension has decay rate equal to its one-step norm. -/
theorem power_rate {m : ℕ} (hK : Fintype.card K = 2 ^ (2*m)) (hm : 1 ≤ m)
    (P : Equiv.Perm K) {d : ℕ} (hd : ∀ x, P x = x ^ d)
    (hc : Contracts P ((((2 : ℝ)^m + 2) / Fintype.card K) ^ 2)) :
    rate P = ((2 : ℝ)^m + 2) / Fintype.card K :=
  frob_rate hK hm P (fun y => by rw [hd, hd]; ring) hc

end Even
end KeyAlternating
