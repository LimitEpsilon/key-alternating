import KeyAlternating.TraceLoss

/-!
# Powered norm and distance from trace loss

The projection has squared Frobenius norm N - 2, whereas the centered
matrix has N - 1 potentially nonzero rows. These two counts give the
different constants in the operator and statistical distance bounds.
-/

open Finset Matrix

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V)
local notation "N" => (Fintype.card V : ℝ)
local notation "D" => (deviations P)

/-- Upper bound on the squared Euclidean operator norm after k steps. -/
def ContractsAt (k : ℕ) (c : ℝ) : Prop :=
  ∀ x : V → ℝ, x 0 = 0 → ∑ a, x a = 0 →
    ∑ b, (∑ a, x a * diffLaw P k a b)^2 ≤ c * ∑ a, x a^2

lemma contractsAt_one (c : ℝ) : ContractsAt P 1 c ↔ Contracts P c := by
  simp [ContractsAt,Contracts,diffLaw,ite_mul]

variable [Module (ZMod 2) V]

lemma proj_deviations (k : ℕ) : projM * D k = D k := by
  induction k with
  | zero => rw [deviations_zero,projM_mul_projM]
  | succ k ih => rw [deviations_succ,← Matrix.mul_assoc,ih]

include hN

lemma rowEnergy_le_factor {k : ℕ} {c : ℝ} (hc : ContractsAt P k c) :
    rowEnergy P k ≤ c * (N-2) := by
  have point (a : V) : ∑ b, D k a b ^ 2 ≤ c * ∑ b, D 0 a b ^ 2 := by
    obtain ⟨hz,hs⟩ := deviations_row P hN 0 a
    have eq (b : V) : ∑ x, D 0 a x * diffLaw P k x b = D k a b := by
      have term (x : V) : D 0 a x * D k x b = D 0 a x * diffLaw P k x b - D 0 a x * unifNZ V b := by
        by_cases hx : x = 0
        · rw [hx,hz]; ring
        simp [deviations,hx,mul_sub]
      have h : D 0 * D k = D k := by rw [deviations_zero,proj_deviations]
      have u : (D 0 * D k) a b = D k a b := by rw [h]
      simpa only [Matrix.mul_apply,term,sum_sub_distrib,← sum_mul,hs,zero_mul,sub_zero] using u
    simpa only [eq] using hc _ hz hs
  rw [← rowEnergy_zero P hN,rowEnergy_sum,rowEnergy_sum,Finset.mul_sum]
  exact sum_le_sum fun a _ => point a

lemma rowEnergy_le_worst (k : ℕ) :
    rowEnergy P k ≤ 2 * (N-1) * worst P k ^ 2 := by
  have hn : 1 < N := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have point (a : V) (ha : a ∈ univ.erase (0:V)) :
      ∑ b, (diffLaw P k a b - unifNZ V b)^2 ≤ 2 * worst P k ^ 2 := by
    have lo := centered_norm (v := fun b => diffLaw P k a b - unifNZ V b)
      (by rw [sum_sub_distrib,sum_diffLaw,sum_uniform hn,sub_self])
    have hi := pow_le_pow_left₀ (tv_nonneg _ _) (tv_le_worst P k (ne_of_mem_erase ha)) 2
    unfold tv at hi
    linarith only [lo,hi]
  rw [rowEnergy_erase]
  refine (sum_le_sum point).trans ?_
  rw [sum_const,nsmul_eq_mul,card_erase_zero]
  exact le_of_eq (by ring)

end KeyAlternating
