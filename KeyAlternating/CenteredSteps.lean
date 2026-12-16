import KeyAlternating.Ladder
import KeyAlternating.Radius

/-!
# The centered difference chain at all steps

At time zero the centered matrix is the orthogonal projection off the
constant and zero directions. This convention keeps both discarded
directions out of the trace loss at the first step.
-/

open Finset Matrix

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V)
local notation "N" => (Fintype.card V : ℝ)

/-- The rows are the deviations of the difference laws, with a zero row at zero. -/
noncomputable def deviations (k : ℕ) : Matrix V V ℝ :=
  Matrix.of fun a b => if a = 0 then 0 else diffLaw P k a b - unifNZ V b

lemma deviations_zero : deviations P 0 = projM := by
  ext a b
  by_cases ha : a = 0
  · simp [deviations,projM,ha]
  by_cases hb : b = 0
  · simp [deviations,projM,diffLaw,unifNZ,ha,hb]
  simp [deviations,projM,diffLaw,unifNZ,ha,hb]

lemma deviations_succ (k : ℕ) :
    deviations P (k+1) = deviations P k * Matrix.of (kernel P) := by
  ext a b
  by_cases ha : a = 0
  · simp [deviations,ha,Matrix.mul_apply]
  simp [deviations,ha,Matrix.mul_apply,diffLaw,sub_mul,sum_sub_distrib,unifNZ_stationary]

variable [Module (ZMod 2) V]

lemma vecMul_projection (x : V → ℝ) : x ᵥ* projM = proj x := by
  rw [← Matrix.mulVec_transpose,← Matrix.conjTranspose_eq_transpose_of_trivial,
    projM_isHermitian.eq,StarEven.projM_mulVec]

include hN

lemma deviations_row (k : ℕ) (a : V) :
    deviations P k a 0 = 0 ∧ ∑ b, deviations P k a b = 0 := by
  by_cases ha : a = 0
  · simp [deviations,ha]
  have h : 1 < N := by exact_mod_cast (show 1 < Fintype.card V by omega)
  simp only [deviations,Matrix.of_apply,ha,ite_false,sum_sub_distrib,sum_diffLaw,
    sum_uniform h,sub_self,diffLaw_zero_of_ne P k ha,show unifNZ V 0 = 0 by simp [unifNZ],and_self]

lemma deviations_proj (k : ℕ) : deviations P k * projM = deviations P k := by
  ext a b
  change (deviations P k a ᵥ* projM) b = _
  rw [vecMul_projection,proj,← sum_eq_sum_erase (deviations_row P hN k a).1,
    (deviations_row P hN k a).2,zero_div,sub_zero]
  split_ifs with h
  · subst b; exact (deviations_row P hN k a).1.symm
  · rfl

lemma deviations_step (k : ℕ) : deviations P k * deviations P 1 = deviations P (k+1) := by
  rw [deviations_succ P 0,deviations_zero,← Matrix.mul_assoc,deviations_proj P hN,deviations_succ]

/-- All input vectors are projected before applying the one-step bound. -/
lemma deviations_bound {c : ℝ} (hc : Contracts P c) (hc' : 0 ≤ c)
    (k : ℕ) (x : V → ℝ) :
    ∑ b, (x ᵥ* deviations P k) b ^ 2 ≤ c^k * ∑ b, proj x b ^ 2 := by
  induction k with
  | zero => rw [deviations_zero,vecMul_projection,pow_zero,one_mul]
  | succ k ih =>
    have row : (x ᵥ* deviations P k) 0 = 0 := by
      simp [vecMul,dotProduct,(deviations_row P hN k _).1]
    have tot : ∑ b, (x ᵥ* deviations P k) b = 0 := by
      simp only [vecMul,dotProduct]
      rw [sum_comm]
      simp only [← mul_sum,(deviations_row P hN k _).2,mul_zero,sum_const_zero]
    rw [deviations_succ,← Matrix.vecMul_vecMul,pow_succ',mul_assoc]
    exact (hc _ row tot).trans (mul_le_mul_of_nonneg_left ih hc')

/-- One step loses a positive semidefinite quadratic form. -/
theorem step_loss_psd {c : ℝ} (hc : Contracts P c) (hc' : 0 ≤ c) :
    (c • projM - deviations P 1 * (deviations P 1)ᴴ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((projM_isHermitian.smul (IsSelfAdjoint.all _)).sub
      (posSemidef_self_mul_conjTranspose _).isHermitian) fun x => ?_
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,dot_projM hN,smul_eq_mul,
    ← mulVec_mulVec,dotProduct_mulVec,mulVec_conjTranspose,star_trivial,star_trivial,sub_nonneg]
  simpa only [dotProduct,sq,pow_one] using deviations_bound P hN hc hc' 1 x

/-- The same power bound holds for column vectors by duality. -/
theorem power_loss_psd {c : ℝ} (hc : Contracts P c) (hc' : 0 ≤ c) (k : ℕ) :
    (c^k • (1 : Matrix V V ℝ) - (deviations P k)ᴴ * deviations P k).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (posSemidef_conjTranspose_mul_self _).isHermitian) fun x => ?_
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_trivial,star_trivial,sub_nonneg]
  let y := deviations P k *ᵥ x
  have proj_le : ∑ a, proj y a ^ 2 ≤ ∑ a, y a ^ 2 := by
    rw [sum_sq_proj hN]
    have hn : 1 < N := by exact_mod_cast (show 1 < Fintype.card V by omega)
    exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by linarith))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  have u := (deviations_bound P hN hc hc' k y).trans
    (mul_le_mul_of_nonneg_left proj_le (by positivity))
  have p := (sum_mul_sq_le_sq_mul_sq univ (y ᵥ* deviations P k) x).trans
    (mul_le_mul_of_nonneg_right u (by positivity))
  have eq : ∑ a, (y ᵥ* deviations P k) a * x a = ∑ a, y a ^ 2 := by
    rw [← dotProduct,← dotProduct_mulVec]
    simp only [dotProduct,sq,y]
  rw [eq] at p
  change y ⬝ᵥ y ≤ c^k * (x ⬝ᵥ x)
  simp only [dotProduct,← sq]
  by_cases hy : ∑ a, y a ^ 2 = 0
  · rw [hy]; positivity
  exact le_of_mul_le_mul_left (by linarith only [p]) (lt_of_le_of_ne (by positivity) (Ne.symm hy))

end KeyAlternating
