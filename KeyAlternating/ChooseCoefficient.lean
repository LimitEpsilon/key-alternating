import KeyAlternating.CorrelationMoment

/-!
# Choosing a coefficient from correlation estimates

The second moment converts a uniform bound U for S₂ into a lower bound
on its positive part. An rms bound B for S₃ controls the cost of subtracting
the third return. The conclusion concerns the same coefficient in both sums.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K] (H : K → ℝ)
local notation "q" => (Fintype.card K : ℝ)

/-- The three-return sum, including the zero terms with H(0)=0. -/
def thirdCorr (κ : K) : ℝ := ∑ x, ∑ y, H x * H y * H (κ/x + κ/y)

/-- Under the two upper estimates, some nonzero coefficient gives a score above c. -/
theorem choose_coefficient (hz : H 0 = 0) (mean : ∑ x, H x = 0)
    (energy : ∑ x, H x^2 = q) {U B c : ℝ} (hu : 0 < U) (hb : 0 < B) (hc : 0 < c)
    (uniform : ∀ κ : K, κ ≠ 0 → |corr H κ| ≤ U)
    (rms : ∑ κ, thirdCorr H κ ^ 2 ≤ q * B^2)
    (room : 2*U*(c+2*B) < q^2) :
    ∃ κ : K, κ ≠ 0 ∧ c < q * corr H κ - 2 * thirdCorr H κ := by
  have hq : 0 < q := by positivity
  have cost : ∑ κ, |thirdCorr H κ| ≤ q * B := by
    have h := sum_nonneg (s := univ) (fun κ _ => sq_nonneg (|thirdCorr H κ|-B))
    simp only [sub_sq,sq_abs,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ hb
    linarith only [rms,h]
  have lower : q^2 ≤ U * ∑ κ, |corr H κ| := by
    have m := corr_energy_le H hz
    rw [energy] at m
    rw [mul_sum]
    refine m.trans (sum_le_sum fun κ _ => ?_)
    by_cases h : κ = 0
    · simp [h,corr_zero H hz]
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right (uniform κ h) (abs_nonneg _)
  by_contra! fail
  have point (κ : K) : q * |corr H κ| + q * corr H κ ≤ 2*c + 4 * |thirdCorr H κ| := by
    by_cases h : κ = 0
    · rw [h,corr_zero H hz,abs_zero,mul_zero,zero_add]
      positivity
    rcases le_total (corr H κ) 0 with neg|pos
    · rw [abs_of_nonpos neg]
      linarith [abs_nonneg (thirdCorr H κ)]
    · rw [abs_of_nonneg pos]
      linarith only [fail κ h,le_abs_self (thirdCorr H κ)]
  have h := sum_le_sum (s := univ) fun κ _ => point κ
  rw [sum_add_distrib,← mul_sum,← mul_sum,corr_mean H hz mean,mul_zero,add_zero,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  have top : q * ∑ κ, |corr H κ| ≤ 2*q*(c+2*B) := by linarith only [h,cost]
  linarith only [mul_le_mul_of_nonneg_left lower hq.le,
    mul_le_mul_of_nonneg_left top hu.le,mul_lt_mul_of_pos_left room hq]

end KeyAlternating.Homogeneous
