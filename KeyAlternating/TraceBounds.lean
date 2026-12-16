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

omit hN in
/-- With N = h² and one-step norm at most u/h, every upper bound on the
powered norm is at least L, and the worst-start distance is at least
sqrt((N-2)/(2*(N-1))) times L. -/
theorem trace_bounds (hn : 3 ≤ Fintype.card V) {h u : ℝ} (hh : 0 < h) (hsq : h^2 = N)
    (hu : 1 ≤ u) (hc : Contracts P ((u/h)^2)) (k : ℕ) (hk : k*(1-1/u^2) < 1) :
    let L := (u/h)^k * Real.sqrt (1-k*(1-1/u^2))
    (∀ b : ℝ, 0 ≤ b → ContractsAt P k (b^2) → L ≤ b) ∧
    Real.sqrt ((N-2)/(2*(N-1))) * L ≤ worst P k := by
  intro L
  have h2 : 2 ≤ Fintype.card V := by omega
  have hn' : 2 < N := by exact_mod_cast (show 2 < Fintype.card V by omega)
  have pos : 0 < u := by linarith
  have low : (N-2) * L^2 ≤ rowEnergy P k := by
    have z := trace_loss P h2 hc (by positivity) k
    have eq : 1/N / (u/h)^2 = 1/u^2 := by rw [← hsq]; field_simp
    rw [eq] at z
    unfold L
    rw [mul_pow,Real.sq_sqrt (by linarith),← pow_mul,mul_comm k 2,pow_mul,← mul_assoc]
    exact z
  constructor
  · intro b hb hb'
    apply le_of_sq_le_sq _ hb
    apply le_of_mul_le_mul_left _ (show 0 < N-2 by linarith)
    rw [mul_comm (N-2) (b^2)]
    exact low.trans (rowEnergy_le_factor P h2 hb')
  · apply le_of_sq_le_sq _ (show 0 ≤ worst P k by unfold worst; positivity)
    have p : 0 < N-2 := by linarith
    have q : 0 < 2*(N-1) := by linarith
    rw [mul_pow,Real.sq_sqrt (div_nonneg p.le q.le),div_mul_eq_mul_div,
      div_le_iff₀ q,mul_comm _ (2*(N-1))]
    exact low.trans (rowEnergy_le_worst P h2 k)

end KeyAlternating
