import KeyAlternating.NearInvolution
import KeyAlternating.GeometricReversal
import KeyAlternating.Minimizers

/-!
# Comparing with the edited inverse

The near-minimum claim is relative to every competitor. The directed-edit
comparison is conditional on two estimates for the second permutation:
one large derivative count and an all-step bound on its powered norm.
-/

open Filter Topology

namespace KeyAlternating.Even

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
local notation "N" => (Fintype.card K : ℝ)
local notation "H" => (Real.sqrt N)

/-- A reversible comparator with a one-step norm within a factor 1+10/n
of the minimum. The lower end of the interval is useful for long runs. -/
def Comparator (n : ℕ) (A : Equiv.Perm K) : Prop :=
  A.symm = A ∧ rate A = poweredNorm A 1 ∧
  1+2/(n:ℝ) ≤ H * poweredNorm A 1 ∧ H * poweredNorm A 1 ≤ 1+10/(n:ℝ) ∧
  ∀ R : Equiv.Perm K, poweredNorm A 1 ≤ (1+10/(n:ℝ)) * poweredNorm R 1

include hK in
/-- Choose the involution before choosing the competing permutation. -/
theorem comparator (hn : 10 ≤ n) :
    ∃ A : Equiv.Perm K, Comparator n A ∧
      ∀ Q : Equiv.Perm K, ∀ a b, a ≠ 0 → 4+12*H < ddt Q a b → worst A 1 < worst Q 1 := by
  obtain ⟨A,inv,rho,lo,hi,_,first⟩ := near_comparisons hK hn
  have hN : 3 ≤ Fintype.card K := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : (0:ℝ) < n := by positivity
  have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8 by norm_num) ht (width_lt_sqrt hK hn).le
  have upper : H * poweredNorm A 1 ≤ 1+10/(n:ℝ) := by
    rw [show (10:ℝ) = 2+8 by norm_num,add_div]
    linarith only [hi,b]
  refine ⟨A,⟨inv,rho,lo,upper,fun R => ?_⟩,first⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_lower R hN)
    (show 0 ≤ 1+10/(n:ℝ) by positivity))
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  exact upper

include hK in
/-- A large difference count and a powered norm estimate imply the reversal by step 4n². -/
theorem reversal_of_estimates (hn : 10 ≤ n) :
    ∃ A : Equiv.Perm K, Comparator n A ∧
      ∀ Q : Equiv.Perm K, (∃ a b, a ≠ 0 ∧ 4+12*H < ddt Q a b) →
        (∀ k : ℕ, 0 < k → poweredNorm Q k ≤ N * ((1+1/(n:ℝ))/H)^k) →
        worst A 1 < worst Q 1 ∧ (∀ k : ℕ, 4*n^2 ≤ k → N * worst Q k ≤ worst A k) ∧
        Tendsto (fun k => worst Q k / worst A k) atTop (𝓝 0) := by
  obtain ⟨A,h,first⟩ := comparator hK hn
  refine ⟨A,h,?_⟩
  rintro Q ⟨a,b,ha,big⟩ bound
  exact ⟨first Q a b ha big,fun _ hk => reversal_cutoff hK (by omega) A Q h.1 h.2.2.1 bound hk,
    reversal_ratio_tendsto hK (by omega) A Q h.1 h.2.2.1 bound⟩

include hK in
omit [CharP K 2] in
lemma Comparator.one_step {A : Equiv.Perm K} (h : Comparator n A) (hn : 21 ≤ n) :
    poweredNorm A 1 < 1 ∧ worst A 1 < 3/4 := by
  have ht : (21:ℝ) ≤ n := by exact_mod_cast hn
  have hlt := width_lt_sqrt hK (by omega)
  have b : 10/(n:ℝ) < 1/2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have upper : H * poweredNorm A 1 < 3/2 := by linarith only [h.2.2.2.1,b]
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ H by positivity)
    linarith
  · have h' := (worst_le_poweredNorm A Fintype.one_lt_card 1).trans_lt
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self N (by norm_num)))
        (poweredNorm_spec A 1).1).trans_lt upper)
    linarith

end KeyAlternating.Even
