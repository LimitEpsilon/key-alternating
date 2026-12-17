import KeyAlternating.ErrorRows

/-!
# Perturbation of the leading matrix in even dimension

One tag entry controls the error.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (C : Channels K I) {s D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

theorem perturb_even (hl : Fintype.card I = 1) (he : ℓ e = 1) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (entry : |r * tagKernel d hK F g 0 e e - 1| ≤ D*(1/s))
    (w : (Fin 2 → ℝ) × (TestIndex I → ℝ)) :
    ‖(system hK d F g ℓ e bit s C evenMap evenInput evenOutput).next w - evenMap w.1‖ ≤
      rowError s D w := by
  have h := entry_zero hK d F g ℓ e bit evenInput w even_reads he hs hsq ht hd entry (Or.inl rfl)
  have er := error_size w hd hs
  have h0 : 0 ≤ rowError s D w := (by positivity : 0 ≤ 5*(D*(1/s)*‖w‖) + 3*‖w.2‖).trans er
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · have hh : ({0} : Finset I) = univ := eq_univ_of_card _ (by simp [hl])
    change |(-(∑ b, (evenInput w.1).first w.2 b) / (Fintype.card I : ℝ)) -
      (-w.1 0 - w.1 1)| ≤ _
    rw [← hh, sum_singleton, hl]
    simp only [Input.first, evenInput, Nat.cast_one, div_one, add_zero]
    apply le_trans _ er
    rw [abs_le]
    constructor <;> linarith only [test_entry w (.inl (false,false,0)),
      test_entry w (.inl (true,false,0)), show 0 ≤ D*(1/s)*‖w‖ by positivity, norm_nonneg w.2]
  · simp only [evenInput, add_zero] at h
    exact h

end KeyAlternating.Fast
