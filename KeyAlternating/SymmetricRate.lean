import KeyAlternating.Duality
import KeyAlternating.NormRate

/-!
# The powered norm for symmetric difference kernels

For a symmetric difference matrix, Cauchy–Schwarz applied to a vector
and its image after twice as many steps gives the reverse inequality
for squaring the norm. Equality at powers of two fixes all earlier powers.
-/

open Finset Matrix Filter Topology

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V) (hS : ∀ a b, kernel P a b = kernel P b a)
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

include hS

lemma deviations_selfAdjoint (k : ℕ) : (D k)ᴴ = D k := by
  have h : (D 1)ᴴ = D 1 := by
    rw [← deviations_symm]
    ext a b
    simp [deviations,diffLaw,ite_mul,kernel_symm,hS b a]
  induction k with
  | zero => rw [deviations_zero,projM_isHermitian.eq]
  | succ k ih =>
    rw [← deviations_step P hN k,conjTranspose_mul,h,ih,deviations_add P hN,
      deviations_step P hN,Nat.add_comm 1]

lemma poweredNorm_double (k : ℕ) : s (k+k) = s k ^ 2 := by
  refine le_antisymm (by simpa only [sq] using poweredNorm_add_le P hN k k) ?_
  obtain ⟨hp,hc⟩ := poweredNorm_spec P (k+k)
  rw [← Real.le_sqrt (poweredNorm_spec P k).1 hp,poweredNorm_le_iff,Real.sq_sqrt hp]
  refine ⟨Real.sqrt_nonneg _,fun x hx hs => ?_⟩
  have eq : ∑ a, (x ᵥ* D (k+k)) a * x a = ∑ a, (x ᵥ* D k) a ^ 2 := by
    rw [← dotProduct,← deviations_add P hN,← vecMul_vecMul,← dotProduct_mulVec]
    have h : D k *ᵥ x = x ᵥ* D k := by
      rw [← deviations_selfAdjoint P hN hS k,mulVec_conjTranspose,star_trivial,
        star_trivial,deviations_selfAdjoint P hN hS]
    rw [h]
    simp only [dotProduct,sq]
  have bound := hc x hx hs
  simp_rw [← vecMul_deviations P _ x hx hs] at bound ⊢
  apply le_of_sq_le_sq _ (by positivity)
  rw [← eq,mul_pow,sq (∑ a, x a^2),← mul_assoc]
  exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans (mul_le_mul_of_nonneg_right bound (by positivity))

/-- For a symmetric kernel the one-step bound is attained at powers of two. -/
theorem poweredNorm_dyadic (j : ℕ) : s (2^j) = s 1 ^ (2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul,← ih, Nat.mul_two,poweredNorm_double P hN hS]

/-- For a symmetric kernel the Euclidean operator norm at every positive step
is exactly the corresponding power of its one-step norm. -/
theorem poweredNorm_of_symmetric (k : ℕ) (hk : 0 < k) : s k = s 1 ^ k := by
  refine le_antisymm (poweredNorm_le_pow P k hN) ?_
  have hs := (poweredNorm_spec P 1).1
  rcases hs.eq_or_lt with eq | pos
  · rw [← eq,zero_pow hk.ne']
    exact (poweredNorm_spec P k).1
  let j := 2^k-k
  have h : k+j = 2^k := Nat.add_sub_of_le (Nat.lt_two_pow_self (n := k)).le
  apply le_of_mul_le_mul_right _ (show 0 < s 1 ^ j by positivity)
  rw [← pow_add,h,← poweredNorm_dyadic P hN hS k,← h]
  exact (poweredNorm_add_le P hN k j).trans
    (mul_le_mul_of_nonneg_left (poweredNorm_le_pow P j hN) (poweredNorm_spec P k).1)

omit hN in
/-- The asymptotic rate of a symmetric kernel equals its one-step Euclidean norm. -/
theorem rate_of_symmetric (hn : 3 ≤ Fintype.card V) : rate P = s 1 := by
  have same : Tendsto (fun k : ℕ => s k ^ (1 / (k : ℝ))) atTop (𝓝 (s 1)) := by
    refine (geometric_root (by norm_num : (0:ℝ) < 1) (poweredNorm_spec P 1).1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [one_mul,poweredNorm_of_symmetric P (by omega) hS k hk]
  exact tendsto_nhds_unique (poweredNorm_root_tendsto P hn) same

omit hN in
/-- The decay rate of a symmetric kernel gives a lower bound at every positive step. -/
theorem symmetric_tv_lower (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k) :
    s 1 ^ k ≤ 2 * worst P k := by
  rw [← rate_of_symmetric P hS hn]
  exact rate_pow_le_worst P hk

omit hS hN

variable (hP : P.symm = P)
include hP

omit [Module (ZMod 2) V] in
lemma kernel_symmetric_of_involution (a b : V) : kernel P a b = kernel P b a := by
  rw [← kernel_symm P a b,hP]

include hN in
/-- An involution attains the iterated one-step norm at every positive step. -/
theorem poweredNorm_of_involution (k : ℕ) (hk : 0 < k) : s k = s 1 ^ k :=
  poweredNorm_of_symmetric P hN (kernel_symmetric_of_involution P hP) k hk

/-- For an involution the decay rate equals the one-step norm. -/
theorem rate_of_involution (hn : 3 ≤ Fintype.card V) : rate P = s 1 :=
  rate_of_symmetric P (kernel_symmetric_of_involution P hP) hn

/-- The worst error of an involution is at least half the powered norm. -/
theorem involution_tv_lower (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k) :
    s 1 ^ k ≤ 2 * worst P k :=
  symmetric_tv_lower P (kernel_symmetric_of_involution P hP) hn hk

end KeyAlternating
