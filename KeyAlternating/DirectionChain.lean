import KeyAlternating.DirectionRows
import KeyAlternating.DirectionScale
import KeyAlternating.DirectionStep

/-!
# The direction chain at every step

Against a centered test of the direction, the full difference chain acts
by the normalized direction operator divided by the word count. Starting
with any nonzero difference, this identity iterates without a scale term.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
    (f g : Equiv.Perm K) (hf : f 0 = 0) (hm : ∀ t x, f (t*x) = f t * f x)
    (hg : ∀ t, f t = t * g t) {κ : K} (hκ : κ ≠ 0) (c : K)
local notation "q" => (Fintype.card K : ℝ)
local notation "P" => (perm f hf hκ c)
local notation "H" => (fiberExcess (fun x => x + f x + c))
local notation "T" => (directionStep H κ)

include hm hg

/-- The full kernel induces the rank-one term plus the fiber perturbation. -/
theorem direction_kernel {a : K × K} (ha : a ≠ 0)
    (X : Option K → ℝ) (center : ∑ u, X u = 0) :
    q * ∑ b, kernel P a b * X (direction b) = T X (direction a) := by
  apply mul_left_cancel₀ (show q ≠ 0 by positivity)
  rw [← mul_assoc, ← sq, ← directionRow_kernel]
  by_cases hy : a.2 = 0
  · rw [directionRow_horizontal f hf hκ c ha hy]
    simp [direction, hy, directionStep, spike, perturb, sq, mul_assoc]
  let u := a.1/a.2
  have e : a.2 • (u, (1:K)) = a := by
    ext <;> simp [u, mul_div_cancel₀ _ hy]
  have same : directionRow P a X = directionRow P (u,1) X :=
    (congrArg (fun t => directionRow P t X) e.symm).trans
      (directionRow_scale f hf hm hκ c (u,1) X hy)
  rw [same, directionRow_finite f g hf hm hg hκ c u X, direction, ite_eq_right hy]
  exact direction_finite_formula _ hκ u X center

/-- Iteration gives the normalized expectation from every nonzero start. -/
theorem direction_law {a : K × K} (ha : a ≠ 0) (k : ℕ)
    (X : Option K → ℝ) (center : ∑ u, X u = 0) :
    q^k * ∑ b, diffLaw P k a b * X (direction b) = T^[k] X (direction a) := by
  induction k generalizing X with
  | zero => simp [diffLaw, ite_mul]
  | succ k ih =>
    have centered := directionStep_centered H (sum_fiberExcess _) κ X
    rw [Function.iterate_succ_apply, ← ih (T X) centered, pow_succ, mul_assoc]
    apply congrArg (q^k * ·)
    simp only [diffLaw, sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · simp [hb, diffLaw_zero_of_ne P k ha]
    rw [← direction_kernel f g hf hm hg hκ c hb X center]
    simp only [mul_assoc, ← mul_sum, mul_left_comm q]

end KeyAlternating.Homogeneous
