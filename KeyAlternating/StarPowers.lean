import KeyAlternating.PoweredNorm
import KeyAlternating.PowerRate

/-!
# Powers under condition (★)

On the centered subspace every step divides the squared length by the
group size. The bounds on statistical distance have the same limiting
root even for a fixed nonzero starting difference.
-/

open Finset Filter Topology

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (hP : Star P)
local notation "N" => (Fintype.card V : ℝ)

include hP

lemma star_step_eq (x : V → ℝ) (hz : x 0 = 0) (hs : ∑ a, x a = 0) :
    ∑ b, (∑ a, x a * kernel P a b)^2 = (1/N) * ∑ a, x a^2 := by
  have vanish (a b : V) : x a * x b * (delta P a b : ℝ) = 0 := by
    by_cases ha : a = 0
    · simp [ha,hz]
    by_cases hb : b = 0
    · simp [hb,hz]
    rw [delta_eq_zero_of_star P hP ha hb,Int.cast_zero,mul_zero]
  have h := sum_sq_step_delta P x hz hs
  simp only [vanish,sum_const_zero,add_zero] at h
  apply mul_left_cancel₀ (show N^2 ≠ 0 by positivity)
  rw [h]
  field_simp

/-- The squared Euclidean length after k steps is exactly the initial
squared length times N⁻ᵏ, for every centered vector. -/
theorem star_power_eq (k : ℕ) (x : V → ℝ) (hz : x 0 = 0) (hs : ∑ a, x a = 0) :
    ∑ b, (∑ a, x a * diffLaw P k a b)^2 = (1/N)^k * ∑ a, x a^2 := by
  induction k with
  | zero => simp [diffLaw,mul_ite]
  | succ k ih =>
    let y := fun b => ∑ a, x a * diffLaw P k a b
    have hy : y 0 = 0 := by
      refine sum_eq_zero fun a _ => ?_
      by_cases ha : a = 0
      · simp [ha,hz]
      rw [diffLaw_zero_of_ne P k ha,mul_zero]
    have sy : ∑ b, y b = 0 := by
      unfold y
      rw [sum_comm]
      simp only [← mul_sum,sum_diffLaw,mul_one,hs]
    have step (b : V) : ∑ a, x a * diffLaw P (k+1) a b = ∑ a, y a * kernel P a b := by
      simp only [diffLaw,y,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    simp_rw [step]
    rw [star_step_eq P hP y hy sy,show ∑ b, y b^2 = _ from ih,pow_succ',mul_assoc]

/-- The least squared operator bound at step k is N⁻ᵏ. -/
theorem contractsAt_iff_of_star (hN : 3 ≤ Fintype.card V) (k : ℕ) (c : ℝ) :
    ContractsAt P k c ↔ (1/N)^k ≤ c := by
  constructor
  · intro hc
    have h2 : 2 ≤ Fintype.card V := by omega
    have hp : 0 < N-2 := by
      have : (3:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have low := trace_loss P h2 (contracts_of_star P hP) (by positivity) k
    rw [div_self (by positivity : 1/N ≠ 0),sub_self,mul_zero,sub_zero,mul_one] at low
    apply le_of_mul_le_mul_left _ hp
    rw [mul_comm (N-2) c]
    exact low.trans (rowEnergy_le_factor P h2 hc)
  · intro hc x hz hs
    rw [star_power_eq P hP k x hz hs]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Every powered norm attains the corresponding power of the optimum. -/
theorem poweredNorm_of_star (hN : 3 ≤ Fintype.card V) (k : ℕ) :
    poweredNorm P k = (1 / Real.sqrt N)^k := by
  have eq : ((1 / Real.sqrt N)^k)^2 = (1/N)^k := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,div_pow,one_pow,Real.sq_sqrt (by positivity)]
  apply le_antisymm
  · rw [poweredNorm_le_iff,contractsAt_iff_of_star P hP hN,eq]
    exact ⟨by positivity,le_rfl⟩
  · apply le_of_sq_le_sq _ (poweredNorm_spec P k).1
    rw [eq]
    exact (contractsAt_iff_of_star P hP hN k _).mp (poweredNorm_spec P k).2

/-- The centered row from any nonzero start has initial squared length
(N-2)/(N-1) and the same exact power law. -/
theorem star_row_eq (k : ℕ) {a : V} (ha : a ≠ 0) :
    ∑ b, (diffLaw P k a b - unifNZ V b)^2 = (N-2)/(N-1) * (1/N)^k := by
  have hn : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0:V),a,Ne.symm ha⟩
  rw [sum_sq_sub_unifNZ _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P k a) hn]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn.ne')
  rw [mul_sub,mul_one_div_cancel (sub_ne_zero.mpr hn.ne'),excess_eq_of_star P hP k ha,
    ← mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr hn.ne'),div_pow,one_pow,mul_one_div]

/-- The limiting root of the statistical distance is the same for every nonzero start. -/
theorem star_tv_root_tendsto (hN : 2 < N) {a : V} (ha : a ≠ 0) :
    Tendsto (fun k : ℕ => tv (diffLaw P k a) (unifNZ V) ^ (1 / (k : ℝ)))
      atTop (𝓝 (1 / Real.sqrt N)) := by
  have h₁ : 0 < N-1 := by linarith
  have h₂ : 0 < N-2 := by linarith
  have upper := worst_root_tendsto P
  rw [rate_star P hP hN] at upper
  have lower := geometric_root (A := Real.sqrt ((N-2)/(2*(N-1)))) (by positivity)
    (show 0 ≤ 1 / Real.sqrt N by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper (fun k => ?_) (fun k => ?_)
  · apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply le_of_sq_le_sq _ (tv_nonneg _ _)
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm k 2,pow_mul,
      div_pow,one_pow,Real.sq_sqrt (by positivity),div_pow,one_pow,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),mul_one_div,mul_comm _ (2*(N-1))]
    exact star_tv_lower P hP k ha
  · exact Real.rpow_le_rpow (tv_nonneg _ _) (tv_le_worst P k ha) (by positivity)

end KeyAlternating
