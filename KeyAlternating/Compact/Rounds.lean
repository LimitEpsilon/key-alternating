import KeyAlternating.RoundComparison

/-!
# Explicit round counts for fast pair mixing

Taking three steps of the difference chain gives a vanishing pair error
in four rounds for both parities. In even dimension two steps already
suffice. Here N denotes the number of blocks.
-/

namespace KeyAlternating.Fast

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] {P : Equiv.Perm V}
    {r A : ℝ} {l d : ℕ} {x y : V}

local notation "N" => (Fintype.card V : ℝ)

omit [DecidableEq V] in
private lemma size_power (hr : 1 ≤ r) (size : N ≤ 2*r^2) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    N^b ≤ 2 * r^(2*b) := by
  have h : (2:ℝ)^b ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb'
  refine (Real.rpow_le_rpow (by positivity) size hb).trans ?_
  rw [Real.mul_rpow (by norm_num) (sq_nonneg r), ← Real.rpow_natCast_mul (by linarith : 0 ≤ r)]
  push_cast
  have hp : 0 < r := by linarith
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- A target exponent for the pair error translates into a linear inequality on the step count. -/
theorem FastMixing.pair_bound (mix : FastMixing P r l d A) (ha : 0 < A)
    (hr : 1 ≤ r) (size : N ≤ 2*r^2) (hxy : x ≠ y)
    (k : ℕ) (hk : 0 < k) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (gain : ((l:ℝ)+3)/2 + 2*b ≤ (1+(2*(d:ℝ))⁻¹)*k) :
    pairError P (k+1) x y ≤ 2*A^(k+1)/N^b := by
  rw [pairError_eq P k hxy]
  refine (tv_le_worst P k (sub_ne_zero.mpr hxy.symm)).trans ((mix.2.2.2 k hk).trans ?_)
  have hp : 0 < r := by linarith
  have h := Real.rpow_le_rpow_of_exponent_le hr gain
  rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le] at h
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ _ * (2*r^(2*b)) := mul_le_mul_of_nonneg_left (size_power hr size hb hb') (by positivity)
    _ = 2*A^(k+1) * (r^(((l:ℝ)+3)/2)*r^(2*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Three cipher rounds already give error O(N^(-1/12)) in even dimension. -/
theorem FastMixing.three_rounds_even (mix : FastMixing P r 1 6 A) (ha : 0 < A)
    (hr : 1 ≤ r) (size : N ≤ 2*r^2) (hxy : x ≠ y) :
    pairError P 3 x y ≤ 2*A^3/N^((1:ℝ)/12) :=
  mix.pair_bound ha hr size hxy 2 (by decide) _ (by norm_num) (by norm_num) (by norm_num)

/-- Four cipher rounds give error O(N^(-5/8)) in even dimension. -/
theorem FastMixing.four_rounds_even (mix : FastMixing P r 1 6 A) (ha : 0 < A)
    (hr : 1 ≤ r) (size : N ≤ 2*r^2) (hxy : x ≠ y) :
    pairError P 4 x y ≤ 2*A^4/N^((5:ℝ)/8) :=
  mix.pair_bound ha hr size hxy 3 (by decide) _ (by norm_num) (by norm_num) (by norm_num)

/-- Four cipher rounds give error O(N^(-1/3)) in odd dimension. -/
theorem FastMixing.four_rounds_odd (mix : FastMixing P r 2 9 A) (ha : 0 < A)
    (hr : 1 ≤ r) (size : N ≤ 2*r^2) (hxy : x ≠ y) :
    pairError P 4 x y ≤ 2*A^4/N^((1:ℝ)/3) :=
  mix.pair_bound ha hr size hxy 3 (by decide) _ (by norm_num) (by norm_num) (by norm_num)

end KeyAlternating.Fast
