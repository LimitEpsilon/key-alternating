import KeyAlternating.CenteredSteps

/-!
# Inverting the public permutation

Inversion transposes the difference table and preserves all upper
bounds on the one-step norm. The derivative supports are transposed too.
-/

open Finset Matrix

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] (P : Equiv.Perm V)

lemma inverse_difference (a b x : V) :
    P.symm (P x + a) - P.symm (P x) = b ↔ P (x+b) - P x = a := by
  rw [Equiv.symm_apply_apply,sub_eq_iff_eq_add,Equiv.symm_apply_eq,sub_eq_iff_eq_add,
    add_comm b,add_comm a,eq_comm]

lemma inverse_support (a b : V) :
    (∃ y, P.symm (y+a) - P.symm y = b) ↔ ∃ x, P (x+b) - P x = a := by
  rw [P.surjective.exists]
  exact exists_congr (inverse_difference P a b)

variable [Fintype V] [DecidableEq V]

lemma kernel_symm (a b : V) : kernel P.symm a b = kernel P b a := by
  unfold kernel law
  rw [← Equiv.sum_comp P (fun y => if P.symm (y+a) - P.symm y = b then (1:ℝ) else 0)]
  simp only [inverse_difference]

/-- The centered difference matrices are adjoint. -/
lemma deviations_symm : deviations P.symm 1 = (deviations P 1)ᴴ := by
  ext a b
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [deviations,hb]
    simp [deviations,hb,unifNZ,diffLaw_zero_of_ne P 1 hb]
  by_cases hb : b = 0
  · simp [deviations,hb,ha,unifNZ,diffLaw_zero_of_ne P.symm 1 ha]
  simp [deviations,ha,hb,unifNZ,diffLaw,ite_mul,kernel_symm]

variable [Module (ZMod 2) V]

/-- The public permutation and its inverse have the same one-step bound. -/
theorem contracts_symm (hN : 2 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c) (hp : 0 ≤ c) :
    Contracts P.symm c := by
  intro x hx hs
  have h := (power_loss_psd P hN hc hp 1).dotProduct_mulVec_nonneg x
  rw [pow_one,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,← mulVec_mulVec,dotProduct_mulVec,← deviations_symm,
    ← show (deviations P.symm 1)ᴴ = deviations P 1 by
      rw [deviations_symm,conjTranspose_conjTranspose],
    mulVec_conjTranspose,star_trivial,star_trivial,sub_nonneg] at h
  have eq (b : V) : (x ᵥ* deviations P.symm 1) b = ∑ a, x a * kernel P.symm a b := by
    have ht (a : V) : x a * deviations P.symm 1 a b =
        x a * kernel P.symm a b - x a * unifNZ V b := by
      by_cases ha : a = 0
      · simp [ha,hx]
      simp [deviations,diffLaw,ite_mul,ha,mul_sub]
    simp only [vecMul,dotProduct,ht,sum_sub_distrib,← sum_mul,hs,zero_mul,sub_zero]
  simpa only [dotProduct,eq,sq] using h

/-- Condition (★) is closed under functional inversion. -/
theorem Star.symm (hP : Star P) (hN : 2 ≤ Fintype.card V) : Star P.symm :=
  star_of_contracts _ (contracts_symm P hN (contracts_of_star _ hP) (by positivity))

end KeyAlternating
