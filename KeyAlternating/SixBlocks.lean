import KeyAlternating.DecayProfile
import KeyAlternating.NormRate

/-!
# A uniform comparison of worst-pair errors

Each complete block absorbs one factor of the square root of the word count.
One additional step absorbs the constants uniformly in the number of steps.
-/

open Filter

namespace KeyAlternating.Fast

variable {d l : ℕ} {A : ℝ}

private lemma blocks_small (p : ℕ) (ha : 0 < A) (hd : 1 ≤ d) :
    ∀ᶠ r : ℝ in atTop, ∀ k : ℕ, 1 + p*d ≤ k →
      2*A*(Real.sqrt r)^p * (2*A / r^((2*(d:ℝ))⁻¹))^k < 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := tendsto_rpow_atTop (by positivity : 0 < (2*(d:ℝ))⁻¹)
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_ge_atTop (2*A)),
    h.eventually (eventually_gt_atTop (2*A*(2*A)^(1+p*d)))] with r hr small large k hk
  let b := r^((2*(d:ℝ))⁻¹)
  have hb : 0 < b := by unfold b; positivity
  have eq : b^d = Real.sqrt r := by
    unfold b
    rw [← Real.rpow_mul_natCast hr.le,Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have dec := pow_le_pow_of_le_one (by positivity : 0 ≤ 2*A/b) ((div_le_one hb).mpr small) hk
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left dec (by positivity : 0 ≤ 2*A*(Real.sqrt r)^p)) ?_
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity),pow_add b,pow_one,
    Nat.mul_comm p d, pow_mul b,eq,mul_right_comm]
  exact mul_lt_mul_of_pos_right (by simpa only [Nat.mul_comm p d] using large)
    (by positivity)

/-- The initial factor costs l+3 blocks. Each further block saves a factor of the square root. -/
theorem after_blocks (j p : ℕ) (ha : 0 < A) (hd : 1 ≤ d) (hl : j+(l+3) ≤ p) :
    ∀ᶠ r : ℝ in atTop, ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      [Fintype V] [DecidableEq V] {P : Equiv.Perm V}, FastMixing P r l d A →
      (Fintype.card V : ℝ) ≤ 2*r^2 → ∀ Q : Equiv.Perm V,
      1/Real.sqrt (Fintype.card V) ≤ rate Q →
      ∀ k : ℕ, 1 + p*d ≤ k → (Real.sqrt r)^j * worst P k < worst Q k := by
  filter_upwards [eventually_ge_atTop 1, blocks_small p ha hd] with r hr small
    V _ _ _ _ P mix size Q slow k hk
  have hp : 0 < r := by linarith
  have he : (Real.sqrt r)^j * r^(((l:ℝ)+3)/2) ≤ (Real.sqrt r)^p := by
    rw [show ((l:ℝ)+3)/2 = 1/2 * (↑(l+3:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hp.le,← Real.sqrt_eq_rpow,← pow_add]
    exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr hr) hl
  have scale : A / r^(1+(2*(d:ℝ))⁻¹) = (2*A / r^((2*(d:ℝ))⁻¹)) * (1/(2*r)) := by
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp
  have lower : 1/(2*r) ≤ rate Q := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) slow
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  suffices 2 * ((Real.sqrt r)^j * worst P k) < rate Q^k by
    exact lt_of_mul_lt_mul_left (this.trans_le (rate_pow_le_worst Q (by omega))) (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mix.2.2.2 k (by omega)) (by positivity : 0 ≤ (Real.sqrt r)^j))
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [scale,mul_pow]
  calc
    _ = (2*A*((Real.sqrt r)^j * r^(((l:ℝ)+3)/2)) * (2*A / r^((2*(d:ℝ))⁻¹))^k) *
        (1/(2*r))^k := by ring
    _ ≤ (2*A*(Real.sqrt r)^p * (2*A / r^((2*(d:ℝ))⁻¹))^k) * (1/(2*r))^k := by gcongr
    _ < rate Q^k := (mul_lt_of_lt_one_left (by positivity) (small k hk)).trans_le
        (pow_le_pow_left₀ (by positivity) lower k)

/-- Six blocks suffice for the stated ratio at both parities. -/
theorem six_blocks (ha : 0 < A) (hd : 1 ≤ d) (hl : l ≤ 2) :
    ∀ᶠ r : ℝ in atTop, ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      [Fintype V] [DecidableEq V] {P : Equiv.Perm V}, FastMixing P r l d A →
      (Fintype.card V : ℝ) ≤ 2*r^2 → ∀ Q : Equiv.Perm V,
      1/Real.sqrt (Fintype.card V) ≤ rate Q →
      ∀ k : ℕ, 1 + 6*d ≤ k → Real.sqrt r * worst P k ≤ worst Q k := by
  filter_upwards [after_blocks (l := l) 1 6 ha hd (by omega)] with r h V _ _ _ _ P m n Q b k t
  simpa using (h m n Q b k t).le

end KeyAlternating.Fast
