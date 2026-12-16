import KeyAlternating.PoweredNorm

/-!
# Comparing the powered norm, worst distance and spectral radius

At a fixed width the two finite-time measures differ by factors bounded
independently of the number of steps. Their limiting roots therefore agree.
-/

open Finset Filter Topology Matrix
open scoped Matrix.Norms.Operator

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V)
local notation "N" => (Fintype.card V : ℝ)
local notation "D" => (deviations P)

/-- The spectral radius lower bound holds at each positive step. -/
theorem rate_pow_le_worst {k : ℕ} (hk : 0 < k) : rate P ^ k ≤ 2 * worst P k := by
  have h := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) (centered P) k hk.ne').trans
    (spectralRadius_le_nnNorm _)
  simpa only [rate,ENNReal.toReal_pow,ENNReal.coe_toReal,coe_nnNorm,norm_centered_pow P hk]
    using ENNReal.toReal_mono ENNReal.coe_ne_top h

variable (hN : 2 ≤ Fintype.card V)
include hN

/-- The centered point mass has squared norm (N-2)/(N-1). -/
theorem row_sq_le_poweredNorm (k : ℕ) {a : V} (ha : a ≠ 0) :
    ∑ b, (diffLaw P k a b - unifNZ V b)^2 ≤ poweredNorm P k ^ 2 * (1-1/(N-1)) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 1 < N := by linarith
  obtain ⟨hz,hs⟩ := deviations_row P hN 0 a
  have eq (b : V) : ∑ x, D 0 a x * diffLaw P k x b = diffLaw P k a b - unifNZ V b := by
    rw [← vecMul_deviations P k _ hz hs]
    change (D 0 * D k) a b = _
    rw [deviations_zero,proj_deviations]
    simp [deviations,ha]
  have bound := (poweredNorm_spec P k).2 _ hz hs
  have initial : ∑ b, D 0 a b ^ 2 = 1 - 1/(N-1) := by
    simp only [deviations,Matrix.of_apply,ha,ite_false]
    rw [sum_sq_sub_unifNZ _ (diffLaw_zero_of_ne P 0 ha) (sum_diffLaw P 0 a) hn']
    simp [coll,diffLaw,apply_ite (· ^ 2 : ℝ → ℝ)]
  simp_rw [eq] at bound
  rwa [initial] at bound

/-- Each centered matrix entry is bounded in magnitude by the operator norm. -/
theorem entry_le_poweredNorm (k : ℕ) {a : V} (ha : a ≠ 0) (b : V) :
    |diffLaw P k a b - unifNZ V b| ≤ poweredNorm P k := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  apply le_of_sq_le_sq _ (poweredNorm_spec P k).1
  rw [sq_abs]
  refine (single_le_sum (f := fun x => (diffLaw P k a x - unifNZ V x)^2)
    (fun x _ => sq_nonneg _) (mem_univ b)).trans ((row_sq_le_poweredNorm P hN k ha).trans ?_)
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (one_div_nonneg.mpr (by linarith)))

/-- Apply the operator bound to the centered point mass. -/
theorem worst_le_poweredNorm (k : ℕ) :
    2 * worst P k ≤ Real.sqrt (N-2) * poweredNorm P k := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 1 < N := by linarith
  have hp := (poweredNorm_spec P k).1
  rw [mul_comm (2:ℝ),← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply worst_le _ _ (by positivity)
  intro a ha
  have bound := row_sq_le_poweredNorm P hN k ha
  rw [sum_sq_sub_unifNZ _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P k a) hn'] at bound
  have tvb := tv_sq_le_coll _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P k a) hn'
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (sub_nonneg.mpr hn)]
  have h := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ N-1)
  rw [mul_sub,mul_one_div_cancel (by linarith : N-1 ≠ 0),mul_left_comm (N-1),
    mul_sub,mul_one,mul_one_div_cancel (by linarith : N-1 ≠ 0)] at h
  linarith only [h,tvb]

/-- The sum of the squared row lengths bounds the squared operator norm. -/
theorem poweredNorm_le_worst (k : ℕ) :
    poweredNorm P k ≤ Real.sqrt (2*(N-1)) * worst P k := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hw : 0 ≤ worst P k := NNReal.coe_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by linarith)]
  exact (poweredNorm_sq_le_energy P k).trans (rowEnergy_le_worst P hN k)

/-- The upper bound from the one-step norm, in the same normalization as the radius. -/
theorem worst_le_one_step (k : ℕ) :
    2 * worst P k ≤ Real.sqrt (N-2) * poweredNorm P 1 ^ k :=
  (worst_le_poweredNorm P hN k).trans
    (mul_le_mul_of_nonneg_left (poweredNorm_le_pow P k hN) (Real.sqrt_nonneg _))

omit hN in
/-- The limiting root of the powered norm equals the decay rate. -/
theorem poweredNorm_root_tendsto (hn : 3 ≤ Fintype.card V) :
    Tendsto (fun k : ℕ => poweredNorm P k ^ (1 / (k : ℝ))) atTop (𝓝 (rate P)) := by
  have h2 : 2 ≤ Fintype.card V := by omega
  have hi : (3:ℝ) ≤ N := by exact_mod_cast hn
  have p : 0 < N-2 := by linarith
  have q : 0 < 2*(N-1) := by linarith
  have root (a : ℝ) (ha : 0 < a) :
      Tendsto (fun k : ℕ => (a * worst P k) ^ (1/(k:ℝ))) atTop (𝓝 (rate P)) := by
    have h := (geometric_root ha (show (0:ℝ) ≤ 1 by norm_num)).mul (worst_root_tendsto P)
    simp only [one_pow,mul_one,one_mul] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact (Real.mul_rpow ha.le (show 0 ≤ worst P k from NNReal.coe_nonneg _)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (root (2/Real.sqrt (N-2)) (by positivity)) (root (Real.sqrt (2*(N-1))) (by positivity)) ?_ ?_
  · filter_upwards with k
    have hw : 0 ≤ worst P k := NNReal.coe_nonneg _
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (Real.sqrt _)]
    exact worst_le_poweredNorm P h2 k
  · exact Eventually.of_forall fun k => Real.rpow_le_rpow (poweredNorm_spec P k).1
      (poweredNorm_le_worst P h2 k) (by positivity)

end KeyAlternating
