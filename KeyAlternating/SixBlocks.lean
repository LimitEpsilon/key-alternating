import KeyAlternating.DecayProfile
import KeyAlternating.NormRate

/-!
# A uniform comparison of worst-pair errors

After the first step, six blocks suffice to absorb the initial factor in the
distance estimate. The same word-size threshold works for every later step
and for every competitor whose rate is at least the square-root benchmark.
-/

open Filter

namespace KeyAlternating.Fast

variable {d l : ℕ} {A : ℝ}

/-- The first six blocks supply a factor of r³. The extra step absorbs the constants. -/
private lemma six_blocks_small (ha : 0 < A) (hd : 1 ≤ d) :
    ∀ᶠ r : ℝ in atTop, ∀ k : ℕ, 1 + 6*d ≤ k →
      2*A*r^3 * (2*A / r^((2*(d:ℝ))⁻¹))^k ≤ 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := tendsto_rpow_atTop (by positivity : 0 < (2*(d:ℝ))⁻¹)
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_ge_atTop (2*A)),
    h.eventually (eventually_ge_atTop (2*A*(2*A)^(1+6*d)))] with r hr small large k hk
  let b := r^((2*(d:ℝ))⁻¹)
  have hb : 0 < b := by unfold b; positivity
  have eq : b^(2*d) = r := by
    simpa [b] using Real.rpow_inv_natCast_pow hr.le (show 2*d ≠ 0 by omega)
  have dec := pow_le_pow_of_le_one (by positivity : 0 ≤ 2*A/b) ((div_le_one hb).mpr small) hk
  refine (mul_le_mul_of_nonneg_left dec (by positivity : 0 ≤ 2*A*r^3)).trans ?_
  rw [div_pow,← mul_div_assoc,div_le_one (by positivity),pow_add b,pow_one,
    show 6*d = 2*d*3 by omega, pow_mul b,eq,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [show 6*d = 2*d*3 by omega] using large)
    (by positivity)

/-- The worst-pair error ratio is at most 1/√r uniformly after six blocks. -/
theorem six_blocks (ha : 0 < A) (hd : 1 ≤ d) (hl : l ≤ 2) :
    ∀ᶠ r : ℝ in atTop, ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      [Fintype V] [DecidableEq V] {P : Equiv.Perm V}, FastMixing P r l d A →
      (Fintype.card V : ℝ) ≤ 2*r^2 → ∀ Q : Equiv.Perm V,
      1/Real.sqrt (Fintype.card V) ≤ rate Q →
      ∀ k : ℕ, 1 + 6*d ≤ k → Real.sqrt r * worst P k ≤ worst Q k := by
  filter_upwards [eventually_ge_atTop 1, six_blocks_small ha hd] with r hr small
    V _ _ _ _ P mix size Q slow k hk
  have hp : 0 < r := by linarith
  have he : Real.sqrt r * r^(((l:ℝ)+3)/2) ≤ r^3 := by
    have hl' : (l:ℝ) ≤ 2 := by exact_mod_cast hl
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]
    simpa using Real.rpow_le_rpow_of_exponent_le hr
      (show (1:ℝ)/2+((l:ℝ)+3)/2 ≤ (↑(3:ℕ):ℝ) by push_cast; linarith)
  have scale : A / r^(1+(2*(d:ℝ))⁻¹) = (2*A / r^((2*(d:ℝ))⁻¹)) * (1/(2*r)) := by
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp
  have lower : 1/(2*r) ≤ rate Q := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) slow
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  suffices 2 * (Real.sqrt r * worst P k) ≤ rate Q^k by
    exact le_of_mul_le_mul_left (this.trans (rate_pow_le_worst Q (by omega))) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mix.2.2.2 k (by omega)) (Real.sqrt_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [scale,mul_pow]
  calc
    _ = (2*A*(Real.sqrt r * r^(((l:ℝ)+3)/2)) * (2*A / r^((2*(d:ℝ))⁻¹))^k) *
        (1/(2*r))^k := by ring
    _ ≤ (2*A*r^3 * (2*A / r^((2*(d:ℝ))⁻¹))^k) * (1/(2*r))^k := by gcongr
    _ ≤ rate Q^k := (mul_le_of_le_one_left (by positivity) (small k hk)).trans
        (pow_le_pow_left₀ (by positivity) lower k)

end KeyAlternating.Fast
