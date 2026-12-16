import KeyAlternating.PoweredNorm
import KeyAlternating.TagNorm

/-!
# The one-step upper bound for inversion in both parities

The exceptional solution contributes twice the inverse permutation.
The rest of the action on centered vectors is a Walsh transform with
the coordinates in inverse order. This works for odd word sizes too.
-/

open Finset

namespace KeyAlternating.Even

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "N" => (Fintype.card K : ℝ)
local notation "I" => (invPerm K)

include hn in
lemma inv_step (f : K → ℝ) (hz : f 0 = 0) (hs : ∑ x, f x = 0) (b : K) :
    N * ∑ a, f a * kernel I a b =
      Fast.wordTransform hK (f ∘ Equiv.inv K) b⁻¹ + 2*f b⁻¹ := by
  by_cases hb : b = 0
  · subst b
    have p (a : K) : f a * kernel I a 0 = 0 := by
      by_cases ha : a = 0
      · simp [ha,hz]
      rw [kernel_zero_right I ha,mul_zero]
    simp only [p,sum_const_zero,mul_zero,inv_zero,hz,add_zero,Fast.word_zero]
    exact (Equiv.sum_comp (Equiv.inv K) f).trans hs |>.symm
  have t (a : K) : N * (f a * kernel I a b) =
      f a * (psi hK (b⁻¹*a⁻¹) : ℝ) + f a + 2 * (if a=b⁻¹ then f a else 0) := by
    by_cases ha : a = 0
    · simp [ha,hz,Ne.symm (inv_ne_zero hb)]
    rw [kernel_eq,mul_comm N,mul_assoc,div_mul_cancel₀ _ (by positivity),
      ddt_inv_psi hK hn ha hb,mul_comm (b⁻¹)]
    split_ifs <;> ring
  rw [mul_sum,sum_congr rfl (fun a _ => t a),sum_add_distrib,sum_add_distrib,hs,add_zero,
    ← mul_sum,sum_ite_eq',ite_eq_left (mem_univ _)]
  unfold Fast.wordTransform
  rw [← Equiv.sum_comp (Equiv.inv K) (fun y => (f ∘ Equiv.inv K) y * (psi hK (b⁻¹*y) : ℝ))]
  simp

include hK hn in
/-- Inversion has the same one-step upper bound in both parities. -/
theorem inv_norm_le : poweredNorm I 1 ≤ (Real.sqrt N + 2) / N := by
  refine (poweredNorm_one _).mpr ⟨by positivity,fun f hz hs => ?_⟩
  let F := f ∘ Equiv.inv K
  let g := Fast.wordTransform hK F
  let t := ∑ a, f a^2
  have hp : 0 < N := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ef : ∑ a, F a ^ 2 = t := Equiv.sum_comp (Equiv.inv K) (fun x => f x ^ 2)
  have eg : ∑ a, g a ^ 2 = N*t := by unfold g; rw [Fast.word_energy hK hn,ef]
  have cross := Real.sum_mul_le_sqrt_mul_sqrt univ g f
  change ∑ b, g b * f b ≤ Real.sqrt (∑ b, g b ^ 2) * Real.sqrt t at cross
  rw [eg,Real.sqrt_mul hp.le,mul_assoc,Real.mul_self_sqrt ht] at cross
  have bound : ∑ b, (g b + 2*f b)^2 ≤ (Real.sqrt N + 2)^2*t := by
    have eq (b : K) : (g b + 2*f b)^2 = g b^2 + 4*(g b*f b) + 4*f b^2 := by ring
    simp only [eq,sum_add_distrib,← mul_sum,eg]
    rw [add_sq,Real.sq_sqrt hp.le]
    unfold t at *
    linarith
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (N^2),mul_sum]
  simp_rw [← mul_pow,inv_step hK hn f hz hs]
  exact (Equiv.sum_comp (Equiv.inv K) (fun x => (g x + 2*f x)^2)).le.trans bound

end KeyAlternating.Even
