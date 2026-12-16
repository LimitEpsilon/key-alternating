import KeyAlternating.TraceBounds

/-!
# The powered two-norm

The least nonnegative norm bound is attained. This gives a real-valued
version of the squared contraction predicates, including at one step.
-/

open Finset Matrix

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (k : ℕ) {c : ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "D" => (deviations P)

/-- The Euclidean operator norm of the k-step chain on centered inputs. -/
noncomputable def poweredNorm : ℝ := sInf {b : ℝ | 0 ≤ b ∧ ContractsAt P k (b^2)}

lemma vecMul_deviations (x : V → ℝ) (h0 : x 0 = 0) (hs : ∑ a, x a = 0) (b : V) :
    (x ᵥ* D k) b = ∑ a, x a * diffLaw P k a b := by
  have term (a : V) : x a * D k a b = x a * diffLaw P k a b - x a * unifNZ V b := by
    by_cases ha : a = 0
    · simp [ha,h0]
    simp [deviations,ha,mul_sub]
  simp only [vecMul,dotProduct,term,sum_sub_distrib,← sum_mul,hs,zero_mul,sub_zero]

lemma contractsAt_energy : ContractsAt P k (rowEnergy P k) := by
  intro x hx hs
  simp_rw [← vecMul_deviations P k x hx hs]
  have p (b : V) : (x ᵥ* D k) b ^ 2 ≤ (∑ a, x a ^ 2) * ∑ a, D k a b ^ 2 :=
    sum_mul_sq_le_sq_mul_sq univ x (fun a => D k a b)
  refine (sum_le_sum fun b _ => p b).trans ?_
  rw [← Finset.mul_sum,sum_comm (f := fun b a => D k a b ^ 2),← rowEnergy_sum,mul_comm]

/-- The infimum is a minimum because each vector imposes a closed inequality. -/
theorem poweredNorm_spec : 0 ≤ poweredNorm P k ∧ ContractsAt P k (poweredNorm P k ^ 2) := by
  let S := {b : ℝ | 0 ≤ b ∧ ContractsAt P k (b^2)}
  have ne : S.Nonempty := by
    refine ⟨Real.sqrt (rowEnergy P k),Real.sqrt_nonneg _,?_⟩
    rw [Real.sq_sqrt (by rw [rowEnergy_sum]; positivity)]
    exact contractsAt_energy P k
  have closed : IsClosed S := by
    simp only [S,ContractsAt,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_le continuous_const continuous_id).inter (isClosed_iInter fun x =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  exact closed.csInf_mem ne ⟨0,fun _ hb => hb.1⟩

/-- A nonnegative upper bound is equivalent to the squared contraction inequality. -/
theorem poweredNorm_le_iff : poweredNorm P k ≤ c ↔ 0 ≤ c ∧ ContractsAt P k (c^2) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := poweredNorm_spec P k
    exact ⟨hn.trans h,fun x hx hs => (hc x hx hs).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn h 2) (by positivity))⟩
  · exact fun h => csInf_le (s := {b : ℝ | 0 ≤ b ∧ ContractsAt P k (b^2)})
      ⟨0,fun _ hb => hb.1⟩ h

lemma poweredNorm_one : poweredNorm P 1 ≤ c ↔ 0 ≤ c ∧ Contracts P (c^2) := by
  rw [poweredNorm_le_iff,contractsAt_one]

lemma poweredNorm_sq_le_energy : poweredNorm P k ^ 2 ≤ rowEnergy P k := by
  have e : 0 ≤ rowEnergy P k := by rw [rowEnergy_sum]; positivity
  rw [← Real.le_sqrt (poweredNorm_spec P k).1 e,poweredNorm_le_iff,Real.sq_sqrt e]
  exact ⟨Real.sqrt_nonneg _,contractsAt_energy P k⟩

variable [Module (ZMod 2) V]

/-- Iterating the one-step bound gives a bound on each power. -/
theorem poweredNorm_le_pow (hN : 2 ≤ Fintype.card V) :
    poweredNorm P k ≤ poweredNorm P 1 ^ k := by
  obtain ⟨hn,hc⟩ := (poweredNorm_one P).mp le_rfl
  refine (poweredNorm_le_iff P k).mpr ⟨by positivity,fun x hx hs => ?_⟩
  have eq : proj x = x := by
    funext a
    rw [proj,← sum_eq_sum_erase hx,hs,zero_div,sub_zero]
    split_ifs with h
    · subst a; exact hx.symm
    · rfl
  have h := deviations_bound P hN hc (sq_nonneg _) k x
  rw [eq,← pow_mul,mul_comm 2 k,pow_mul] at h
  simpa only [vecMul_deviations P k x hx hs] using h

/-- At a fixed width the minimum one-step norm is attained. -/
theorem exists_minimizer (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] :
    ∃ P : Equiv.Perm V, ∀ Q : Equiv.Perm V, poweredNorm P 1 ≤ poweredNorm Q 1 := by
  obtain ⟨P,_,h⟩ := exists_min_image univ (fun Q : Equiv.Perm V => poweredNorm Q 1) univ_nonempty
  exact ⟨P,fun Q => h Q (mem_univ _)⟩

end KeyAlternating
