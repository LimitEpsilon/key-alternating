import KeyAlternating.EvenConstruction

/-!
# The all-step bounds in word-size notation

The constant is independent of the word size, starting difference and step.
The two powers of the word size are the exponents in the fast mixing theorem.
-/

open Filter

namespace KeyAlternating.Fast

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {m l : ℕ} {C D r s : ℝ}

/-- Norm one, the spectral radius bound and the all-step distance bound. -/
def FastMixing (P : Equiv.Perm V) (r : ℝ) (l d : ℕ) (A : ℝ) : Prop :=
  Contracts P 1 ∧ (∀ c, Contracts P c → 1 ≤ c) ∧
    rate P ≤ A / r^(1+(2*(d:ℝ))⁻¹) ∧
    ∀ k : ℕ, 0 < k → worst P k ≤
      A * r^(((l:ℝ)+3)/2) * (A / r^(1+(2*(d:ℝ))⁻¹))^k

/-- A common constant for the bound on the decay rate and the finite-step estimates. -/
noncomputable def uniformConstant (m : ℕ) (C D : ℝ) :=
  max ((blockFactor m C)^((↑(m+4 : ℕ) : ℝ)⁻¹)) (C^(m+3)*D / blockFactor m C)

lemma uniform_pos (m : ℕ) (hc : 1 ≤ C) (D : ℝ) : 0 < uniformConstant m C D := by
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  unfold blockFactor
  positivity

lemma stepFactor_eq (m : ℕ) (hs : 0 < s) (hsq : s^2 = r) (hc : 1 ≤ C) :
    stepFactor m C s / r =
      (blockFactor m C)^((↑(m+4 : ℕ) : ℝ)⁻¹) / r^(1+(2*(↑(m+4 : ℕ) : ℝ))⁻¹) := by
  have hr : 0 < r := hsq ▸ sq_pos_of_pos hs
  have h : r^((2*(↑(m+4 : ℕ) : ℝ))⁻¹) = s^((↑(m+4 : ℕ) : ℝ)⁻¹) := by
    rw [mul_inv,Real.rpow_mul hr.le,← one_div,← Real.sqrt_eq_rpow,← hsq,Real.sqrt_sq hs.le]
  unfold stepFactor
  rw [Real.div_rpow (by unfold blockFactor; positivity) hs.le,Real.rpow_add hr,Real.rpow_one,h]
  ring

lemma fast_profile (P : Equiv.Perm V) (hc : 1 ≤ C)
    (hs : 0 < s) (hsq : s^2 = r) (factor : ∀ c, Contracts P c → 1 ≤ c)
    (radius : rate P ≤ stepFactor m C s / r)
    (dist : ∀ k : ℕ, 0 < k → worst P k ≤
      C^(m+3)*D / blockFactor m C * s^(l+3) * (stepFactor m C s / r)^k) :
    FastMixing P r l (m+4) (uniformConstant m C D) := by
  have hr : 0 < r := hsq ▸ sq_pos_of_pos hs
  have le : stepFactor m C s / r ≤ uniformConstant m C D / r^(1+(2*(↑(m+4:ℕ):ℝ))⁻¹) := by
    rw [stepFactor_eq m hs hsq hc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have eq : r^(((l:ℝ)+3)/2) = s^(l+3) := by
    rw [show ((l:ℝ)+3)/2 = 1/2 * (↑(l+3:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hr.le,← Real.sqrt_eq_rpow,← hsq,Real.sqrt_sq hs.le]
  refine ⟨contracts_one _,factor,radius.trans le,fun k hk => (dist k hk).trans ?_⟩
  rw [eq]
  have ha := uniform_pos m hc D
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (pow_le_pow_left₀ (by unfold stepFactor blockFactor; positivity) le k)
    (by unfold stepFactor blockFactor; positivity) (by positivity)

lemma eventually_large (A : ℝ) : ∀ᶠ m : ℕ in atTop, A < Real.sqrt ((2:ℝ)^m) :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2))).eventually (eventually_gt_atTop A)

end KeyAlternating.Fast
