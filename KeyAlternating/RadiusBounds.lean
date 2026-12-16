import KeyAlternating.Radius

/-!
# Finite-step bounds for the centered matrix

The spectral radius bounds the largest statistical distance from below.
The one-step contraction bounds it from above.
-/

open scoped Matrix.Norms.Operator

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
local notation "N" => (Fintype.card V : ℝ)

/-- The two bounds hold simultaneously at every positive step. -/
theorem radius_bounds (P : Equiv.Perm V) {q : ℝ} (hq : 0 ≤ q)
    (hc : Contracts P (q^2)) (hN : 2 < N) {k : ℕ} (hk : 0 < k) :
    rate P ^ k ≤ 2 * worst P k ∧ 2 * worst P k ≤ Real.sqrt (N-2) * q^k := by
  constructor
  · rw [← norm_centered_pow P hk,rate,← ENNReal.toReal_pow]
    have h := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) (centered P) k hk.ne').trans
      (spectralRadius_le_nnNorm _)
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply worst_le _ _ (by positivity)
  intro a ha
  have h := (tv_sq_le_coll _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P _ a)
    (by linarith)).trans (contracts_excess P hc (sq_nonneg _) k ha)
  rw [← pow_mul,mul_comm 2 k,pow_mul] at h
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by linarith)]
  exact h

end KeyAlternating
