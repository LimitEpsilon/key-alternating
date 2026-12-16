import KeyAlternating.Basic

/-!
# Second moment of a multiplicative convolution

When H vanishes at zero, the value at zero of its multiplicative convolution
also vanishes. Summing over the whole field therefore gives the unnormalized
moments on the multiplicative group. Reindexing two sums expresses the second
moment as a sum of squares of autocorrelations.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K] (H : K → ℝ)

/-- The two-return sum S₂, with the zero term harmless when H(0)=0. -/
def corr (κ : K) : ℝ := ∑ x, H x * H (κ/x)

/-- The inner product with the multiplicative translate by t. -/
def autoCorr (t : K) : ℝ := ∑ x, H x * H (t*x)

variable (hz : H 0 = 0)
include hz

@[simp] lemma corr_zero : corr H 0 = 0 := by simp [corr,hz]

/-- The two-return sum has mean zero when H has mean zero. -/
theorem corr_mean (mean : ∑ z, H z = 0) : ∑ κ, corr H κ = 0 := by
  unfold corr
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx,hz]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)]
  simp only [Equiv.mulLeft₀_apply,mul_div_cancel_left₀ _ hx,← mul_sum,mean,mul_zero]

private lemma corr_inner (t : K) : ∑ z, H z * H (z/t) = autoCorr H t := by
  by_cases ht : t = 0
  · simp [ht,autoCorr,hz]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht)]
  simp only [Equiv.mulLeft₀_apply,mul_div_cancel_left₀ _ ht,autoCorr]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private lemma corr_change (x : K) :
    ∑ κ, ∑ y, H x * H (κ/x) * (H y * H (κ/y)) =
    ∑ z, ∑ t, H x * H (t*x) * (H z * H (z/t)) := by
  by_cases hx : x = 0
  · simp [hx,hz]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)]
  refine sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)]
  refine sum_congr rfl fun t _ => ?_
  simp only [Equiv.mulLeft₀_apply,mul_div_cancel_left₀ _ hx,mul_div_mul_left _ _ hx]
  rw [mul_comm x t]
  ring

/-- The diagonal autocorrelation alone contributes the square of the energy. -/
theorem corr_moment : ∑ κ, corr H κ ^ 2 = ∑ t, autoCorr H t ^ 2 := by
  calc
    _ = ∑ x, ∑ κ, ∑ y, H x * H (κ/x) * (H y * H (κ/y)) := by
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun κ _ => ?_
      rw [corr,sq,sum_mul]
      exact sum_congr rfl fun x _ => mul_sum _ _ _
    _ = ∑ x, ∑ z, ∑ t, H x * H (t*x) * (H z * H (z/t)) :=
      sum_congr rfl (fun x _ => corr_change H hz x)
    _ = ∑ t, autoCorr H t ^ 2 := by
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
      simp only [← mul_sum,corr_inner H hz,← sum_mul]
      exact sum_congr rfl (fun t _ => (sq (autoCorr H t)).symm)

/-- Keeping only the autocorrelation at one gives a lower bound on the second moment. -/
theorem corr_energy_le : (∑ x, H x ^ 2)^2 ≤ ∑ κ, corr H κ ^ 2 := by
  rw [corr_moment H hz]
  have at_one : autoCorr H 1 = ∑ x, H x^2 := by simp [autoCorr,sq]
  rw [← at_one]
  exact single_le_sum (f := fun t => autoCorr H t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)

end KeyAlternating.Homogeneous
