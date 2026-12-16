import KeyAlternating.Directions

/-!
# The centered direction operator

The ordinary rows are uniform away from the vertical direction. On
centered tests their contribution cancels the mean fiber size of the two
exceptional rows, leaving the vertical test and the centered fiber counts.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

/-- Uniform summation over every direction except the vertical one. -/
lemma sum_slopes {κ : K} (hκ : κ ≠ 0) (X : Option K → ℝ) :
    ∑ z, X (slope κ z) = (∑ u, X u) - X (some 0) := by
  have row (z : K) : X (slope κ z) =
      X (some (κ/z)) + if z = 0 then X none - X (some 0) else 0 := by
    by_cases hz : z = 0 <;> simp [slope, direction, hz]
  have perm : ∑ z : K, X (some (κ/z)) = ∑ z : K, X (some z) := by
    simpa [div_eq_mul_inv] using
      Equiv.sum_comp ((Equiv.inv K).trans (Equiv.mulLeft₀ κ hκ)) (fun z => X (some z))
  rw [sum_congr rfl (fun z _ => row z), sum_add_distrib, perm, Fintype.sum_option]
  simp
  ring

/-- The image of the normalized operator consists of centered tests. -/
theorem directionStep_centered (H : K → ℝ) (mean : ∑ u, H u = 0) (κ : K) (X : Option K → ℝ) :
    ∑ u, directionStep H κ X u = 0 := by
  have main : ∑ u : Option K, spike u = 0 := by
    rw [Fintype.sum_option]
    simp [spike]
  have col (z : K) : ∑ u : K, H (u+z) = 0 := (Equiv.sum_comp (Equiv.addRight z) H).trans mean
  unfold directionStep
  rw [sum_add_distrib, ← sum_mul, main, zero_mul, zero_add, Fintype.sum_option]
  simp only [perturb, zero_add, ← mul_sum]
  rw [sum_comm]
  simp only [← sum_mul, col, zero_mul, sum_const_zero, mul_zero]

variable [CharP K 2]

/-- Regroup the two exceptional rows by the value of the direction polynomial. -/
lemma sum_shift_fiber (F : K → K) (u : K) (Y : K → ℝ) :
    ∑ x, Y (u + F x) = (∑ z, fiberExcess F (u+z) * Y z) + ∑ z, Y z := by
  have row (z : K) : fiberExcess F (u+z) * Y z + Y z =
      ∑ x, if u + F x = z then Y z else 0 := by
    have iff (x : K) : u + F x = z ↔ F x = u + z := by
      rw [← add_right_inj u, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp_rw [iff]
    rw [← sum_filter, sum_const, nsmul_eq_mul, fiberExcess]
    ring
  rw [← sum_add_distrib, sum_congr rfl (fun z _ => row z), sum_comm]
  simp

/-- The finite direction row is the sum of the rank-one term and the perturbation. -/
theorem direction_finite_formula (F : K → K) {κ : K} (hκ : κ ≠ 0)
    (u : K) (X : Option K → ℝ) (center : ∑ t, X t = 0) :
    (q-2) * (∑ z, X (slope κ z)) + 2 * ∑ x, X (slope κ (u + F x)) =
      q * directionStep (fiberExcess F) κ X (some u) := by
  rw [sum_shift_fiber F u (fun z => X (slope κ z)), sum_slopes hκ X, center]
  simp only [directionStep, perturb, spike]
  have hq : 0 < q := by positivity
  field_simp
  ring

end KeyAlternating.Homogeneous
