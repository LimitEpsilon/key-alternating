import KeyAlternating.Multiplier
import KeyAlternating.StarPowers
import KeyAlternating.NormRate
import KeyAlternating.InverseUpper

/-!
# One-step minimizers and their powered norms

The odd-width minimum is taken over all permutations. The even-width
power comparison uses a minimum among power permutations only.
-/

open Filter Topology

namespace KeyAlternating

section
open Finset Matrix

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V)
local notation "D" => (deviations P)
local notation "s" => (poweredNorm P)

include hN

lemma deviations_add (j k : ℕ) : D j * D k = D (j+k) := by
  induction k with
  | zero => rw [deviations_zero,deviations_proj P hN,Nat.add_zero]
  | succ k ih =>
    rw [← deviations_step P hN k,← Matrix.mul_assoc,ih,deviations_step P hN,Nat.add_assoc]

/-- The powered norm is submultiplicative. -/
theorem poweredNorm_add_le (j k : ℕ) : s (j+k) ≤ s j * s k := by
  obtain ⟨hj,cj⟩ := poweredNorm_spec P j
  obtain ⟨hk,ck⟩ := poweredNorm_spec P k
  refine (poweredNorm_le_iff P _).mpr ⟨mul_nonneg hj hk, fun x hx hs => ?_⟩
  let y := x ᵥ* D j
  have hy : y 0 = 0 := by simp [y,vecMul,dotProduct,(deviations_row P hN j _).1]
  have sy : ∑ a, y a = 0 := by
    simp only [y,vecMul,dotProduct]
    rw [sum_comm]
    simp only [← mul_sum,(deviations_row P hN j _).2,mul_zero,sum_const_zero]
  have f : ∑ a, y a ^ 2 ≤ s j ^ 2 * ∑ a, x a ^ 2 := by
    simpa only [y,vecMul_deviations P j x hx hs] using cj x hx hs
  simp_rw [← vecMul_deviations P _ x hx hs,← deviations_add P hN,← vecMul_vecMul]
  change ∑ b, (y ᵥ* D k) b ^ 2 ≤ _
  simp_rw [vecMul_deviations P k y hy sy]
  rw [mul_pow,mul_comm (s j ^ 2),mul_assoc]
  exact (ck y hy sy).trans (mul_le_mul_of_nonneg_left f (sq_nonneg _))


end

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V)
local notation "N" => (Fintype.card V : ℝ)

/-- A public permutation minimizing the one-step norm among all permutations. -/
def IsMinimizer : Prop := ∀ Q : Equiv.Perm V, poweredNorm P 1 ≤ poweredNorm Q 1

/-- The norm is one exactly when no smaller one-step factor is possible. -/
theorem norm_one_iff : poweredNorm P 1 = 1 ↔ (∀ c, Contracts P c → 1 ≤ c) := by
  constructor
  · intro eq c hc
    by_contra! lt
    let b := max c 0
    have hb : 0 ≤ b := le_max_right _ _
    have h : poweredNorm P 1 ≤ Real.sqrt b := by
      rw [poweredNorm_one,Real.sq_sqrt hb]
      exact ⟨Real.sqrt_nonneg _,fun x hz hs => (hc x hz hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    rw [eq,Real.le_sqrt (by norm_num) hb,one_pow] at h
    exact h.not_gt (max_lt lt zero_lt_one)
  · intro h
    have lo := h _ ((poweredNorm_one P).mp le_rfl).2
    refine le_antisymm ((poweredNorm_one P).mpr ⟨zero_le_one,?_⟩)
      (le_of_sq_le_sq (by simpa using lo) (poweredNorm_spec P 1).1)
    simpa using contracts_one P

/-- The universal lower bound in the normalization of the operator norm. -/
theorem norm_lower (hN : 3 ≤ Fintype.card V) : 1 / Real.sqrt N ≤ poweredNorm P 1 := by
  apply le_of_sq_le_sq _ (poweredNorm_spec P 1).1
  rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  exact one_div_le_of_contracts P hN ((poweredNorm_one P).mp le_rfl).2

/-- Equality in the universal norm bound is equivalent to condition (★). -/
theorem norm_eq_iff_star (hN : 3 ≤ Fintype.card V) :
    poweredNorm P 1 = 1 / Real.sqrt N ↔ Star P := by
  constructor
  · intro h
    have b := ((poweredNorm_one P).mp h.le).2
    rw [div_pow,one_pow,Real.sq_sqrt (by positivity)] at b
    exact star_of_contracts _ b
  · exact fun h => by simpa only [pow_one] using poweredNorm_of_star P h hN 1

/-- Apply the distance bounds at multiples of k and take limiting roots. -/
theorem rate_pow_le_poweredNorm (hN : 3 ≤ Fintype.card V) (k : ℕ) :
    rate P ^ k ≤ poweredNorm P k := by
  have h2 : 2 ≤ Fintype.card V := by omega
  have hn : 2 < N := by exact_mod_cast (show 2 < Fintype.card V by omega)
  have hr : 0 ≤ rate P := ENNReal.toReal_nonneg
  have b (j : ℕ) : poweredNorm P (k*j) ≤ poweredNorm P k ^ j := by
    induction j with
    | zero => simpa using poweredNorm_le_pow P 0 h2
    | succ j ih =>
      rw [Nat.mul_succ,pow_succ]
      exact (poweredNorm_add_le P h2 _ _).trans
        (mul_le_mul_of_nonneg_right ih (poweredNorm_spec P k).1)
  by_cases hk : k = 0
  · subst k
    have t := (poweredNorm_spec P 0).2
    have c := rowEnergy_le_factor P h2 t
    rw [rowEnergy_zero P h2] at c
    rw [pow_zero]
    apply le_of_sq_le_sq _ (poweredNorm_spec P 0).1
    rw [one_pow]
    exact le_of_mul_le_mul_right (by simpa using c) (by linarith : 0 < N-2)
  refine le_of_tendsto_of_tendsto
    (geometric_root (by norm_num : (0:ℝ) < 1) (pow_nonneg hr k))
    (geometric_root (Real.sqrt_pos.mpr (by linarith : 0 < N-2)) (poweredNorm_spec P k).1) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [one_mul,← pow_mul]
  exact (rate_pow_le_worst P (Nat.mul_pos (Nat.pos_of_ne_zero hk) hj)).trans
    ((worst_le_poweredNorm P h2 _).trans (mul_le_mul_of_nonneg_left (b j) (Real.sqrt_nonneg _)))

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]

/-- At odd widths the Gold permutation shows that every minimizer satisfies (★). -/
theorem minimizer_iff_star {n : ℕ} (hK : Fintype.card K = 2^n) (hn : Odd n)
    (hN : 3 ≤ Fintype.card K) (Q : Equiv.Perm K) : IsMinimizer Q ↔ Star Q := by
  rw [← norm_eq_iff_star Q hN]
  constructor
  · intro h
    have hc := Gold.star hK hn (k := 1) (by simp)
    exact le_antisymm ((h _).trans_eq ((norm_eq_iff_star _ hN).mpr hc)) (norm_lower Q hN)
  · intro eq R
    exact eq.le.trans (norm_lower R hN)

namespace Even

/-- A power permutation minimizing the one-step norm among power permutations. -/
def IsPowerMinimizer (Q : Equiv.Perm K) : Prop :=
  (∃ d : ℕ, ∀ x, Q x = x^d) ∧
  ∀ R : Equiv.Perm K, ∀ d : ℕ, (∀ x, R x = x^d) → poweredNorm Q 1 ≤ poweredNorm R 1

omit [CharP K 2] [Module (ZMod 2) K] in
/-- Inversion extended by zero is a power permutation when the field has at least three elements. -/
theorem inv_is_power (hN : 3 ≤ Fintype.card K) (x : K) : invPerm K x = x^(Fintype.card K-2) := by
  change x⁻¹ = _
  by_cases hx : x = 0
  · simp [hx,zero_pow (by omega : Fintype.card K-2 ≠ 0)]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ',show Fintype.card K-2+1 = Fintype.card K-1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one x hx

variable {m : ℕ} (hK : Fintype.card K = 2^(2*m)) (hm : 1 ≤ m) (Q : Equiv.Perm K)
local notation "α" => (((2:ℝ)^m+2) / Fintype.card K)
include hK hm

/-- Inversion extended by zero minimizes the one-step norm among power permutations. -/
theorem inv_isPowerMinimizer : IsPowerMinimizer (invPerm K) := by
  have hN : 3 ≤ Fintype.card K := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨upper,_,lower⟩ := inv_optimal hK hm
  refine ⟨⟨_,inv_is_power hN⟩,fun R d hd => ?_⟩
  refine ((poweredNorm_one _).mpr ⟨by positivity,upper⟩).trans ?_
  exact le_of_sq_le_sq (lower R d hd _ ((poweredNorm_one R).mp le_rfl).2) (poweredNorm_spec R 1).1

/-- For a minimizing power the norm bound is attained at every positive step. -/
theorem power_minimum (hQ : IsPowerMinimizer Q) :
    poweredNorm Q 1 = α ∧ rate Q = α ∧ ∀ k : ℕ, poweredNorm Q k = α^k := by
  have hN : 3 ≤ Fintype.card K := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨⟨d,hd⟩,best⟩ := hQ
  have upper : poweredNorm Q 1 ≤ α :=
    (best _ _ (inv_is_power hN)).trans ((poweredNorm_one _).mpr ⟨by positivity,inv_contracts hK hm⟩)
  have radius := power_rate hK hm Q hd ((poweredNorm_one _).mp upper).2
  have all (k : ℕ) : poweredNorm Q k = α^k :=
    le_antisymm ((poweredNorm_le_pow Q k (by omega)).trans
      (pow_le_pow_left₀ (poweredNorm_spec Q 1).1 upper k))
      (by rw [← radius]; exact rate_pow_le_poweredNorm Q hN k)
  exact ⟨by simpa using all 1,radius,all⟩

end Even
end KeyAlternating
