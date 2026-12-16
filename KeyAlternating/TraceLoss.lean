import KeyAlternating.CenteredSteps

/-!
# Trace loss over repeated steps

A one-step squared norm at most c bounds the loss of squared Frobenius
norm in each step by the loss at the first step, multiplied by c^k.
This uses the two positive semidefinite defects of the centered chain.
-/

open Finset Matrix

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V) {c : ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "E" => (univ.erase (0 : V))
local notation "D" => (deviations P)

/-- Sum of squared row lengths on the nonzero differences. -/
noncomputable def rowEnergy (k : ℕ) := (D k * (D k)ᴴ).trace

lemma rowEnergy_sum (k : ℕ) : rowEnergy P k = ∑ a, ∑ b, D k a b ^ 2 := by
  simp only [rowEnergy,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    conjTranspose_apply,star_trivial,sq]

variable [Module (ZMod 2) V]

lemma rowEnergy_erase (k : ℕ) :
    rowEnergy P k = ∑ a ∈ E, ∑ b, (diffLaw P k a b - unifNZ V b)^2 := by
  rw [rowEnergy_sum,sum_eq_sum_erase (f := fun a => ∑ b, D k a b ^ 2)
    (by simp [deviations])]
  exact sum_congr rfl fun a ha => by simp [deviations,ne_of_mem_erase ha]

include hN

lemma rowEnergy_zero : rowEnergy P 0 = N-2 := by
  rw [rowEnergy,deviations_zero,projM_isHermitian.eq,trace_projM_projM hN]

/-- Every positive derivative count is at least two. -/
lemma rowEnergy_one : (N-2)*(1/N) ≤ rowEnergy P 1 := by
  have hn : 1 < N := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have point (a : V) (ha : a ∈ E) :
      2/N - 1/(N-1) ≤ ∑ b, (diffLaw P 1 a b - unifNZ V b)^2 := by
    have h : diffLaw P 1 a = kernel P a := by funext b; simp [diffLaw,ite_mul]
    rw [h,sum_sq_sub_unifNZ _ (kernel_zero_right P (ne_of_mem_erase ha)) (sum_law _) hn]
    simpa only [coll,sq,gram] using
      sub_le_sub (two_div_le_gram P (ne_of_mem_erase ha)) (le_refl (1/(N-1)))
  rw [rowEnergy_erase]
  refine le_trans ?_ (sum_le_sum point)
  rw [sum_const,nsmul_eq_mul,card_erase_zero]
  apply le_of_eq
  field_simp
  ring

/-- A trace of a product of two positive semidefinite matrices pays for
the loss in the next step. -/
theorem rowEnergy_step (hc : Contracts P c) (hc' : 0 ≤ c) (k : ℕ) :
    c * rowEnergy P k - rowEnergy P (k+1) ≤
      c^k * (c*(N-2) - rowEnergy P 1) := by
  let X := c • projM - D 1 * (D 1)ᴴ
  have tr : X.trace = c*(N-2) - rowEnergy P 1 := by
    have p : (projM : Matrix V V ℝ).trace = N-2 := by
      simpa only [projM_mul_projM] using trace_projM_projM hN
    unfold X
    rw [trace_sub,trace_smul,smul_eq_mul,p]
    rfl
  have eq : D k * X * (D k)ᴴ = c • (D k * (D k)ᴴ) - D (k+1) * (D (k+1))ᴴ := by
    unfold X
    rw [Matrix.mul_sub,Matrix.mul_smul,deviations_proj P hN,Matrix.sub_mul,
      Matrix.smul_mul,← Matrix.mul_assoc,← deviations_step P hN k,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h := trace_mul_nonneg (power_loss_psd P hN hc hc' k) (step_loss_psd P hN hc hc')
  change 0 ≤ ((c^k • (1 : Matrix V V ℝ) - (D k)ᴴ * D k) * X).trace at h
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,tr,
    ← trace_mul_cycle (D k) X (D k)ᴴ,eq,trace_sub,trace_smul,smul_eq_mul,sub_nonneg] at h
  exact h

/-- The trace loss estimate before taking square roots. -/
theorem trace_loss (hc : Contracts P c) (hc' : 0 < c) (k : ℕ) :
    (N-2) * c^k * (1 - k*(1 - (1/N)/c)) ≤ rowEnergy P k := by
  induction k with
  | zero => simp [rowEnergy_zero P hN]
  | succ k ih =>
    have lo := mul_le_mul_of_nonneg_left ih hc'.le
    have base := mul_le_mul_of_nonneg_left (rowEnergy_one P hN) (pow_nonneg hc'.le k)
    have step := rowEnergy_step P hN hc hc'.le k
    rw [Nat.cast_succ,pow_succ]
    have e : (N-2)*(c^k*c)*(1-((k:ℝ)+1)*(1-(1/N)/c)) =
        c*((N-2)*c^k*(1-k*(1-(1/N)/c))) - c^k*(c*(N-2)-(N-2)*(1/N)) := by
      have : 0 < N := by positivity
      field_simp
      ring
    rw [e]
    linarith only [lo,base,step]

end KeyAlternating
