import KeyAlternating.Compact.Partners
import KeyAlternating.Compact.Scale
import KeyAlternating.PatternSums
import KeyAlternating.InitialTag

/-!
# The normalized and original odd-width coordinates

For scale `e^2`, writing the tag as `e*z` turns the tag permutation into
inversion. The two partner maps can agree at only four inputs.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] {e : K}

/-- In units of `e` the scaled inverse is ordinary inversion, including at zero. -/
theorem scaled_apply (he : e ≠ 0) (z : K) :
    scaledInv (pow_ne_zero 2 he) (e*z) = e*z⁻¹ := by
  change e^2 * (e*z)⁻¹ = e*z⁻¹
  rw [mul_inv, sq, mul_assoc, ← mul_assoc e e⁻¹, mul_inv_cancel₀ he, one_mul]

variable [CharP K 2]

/-- A common gap in the two directions means that the two normalized partners agree. -/
theorem scaled_gap_iff (he : e ≠ 0) (z : K) :
    let F := scaledInv (pow_ne_zero 2 he)
    F (e*z) + F (e*z+e) = e ↔ partner K z = z+1 := by
  have eq (a b : K) : a+b = 1 ↔ a+1 = b := by
    rw [← CharTwo.sub_eq_add a b, sub_eq_iff_eq_add,
      ← CharTwo.sub_eq_add a 1, sub_eq_iff_eq_add, add_comm (1 : K)]
  have cancel (a : K) : e*a = e ↔ a = 1 := by
    simpa using (mul_right_inj' he (b := a) (c := 1))
  intro F
  unfold F
  rw [show e*z+e = e*(z+1) by ring, scaled_apply he, scaled_apply he, ← mul_add,
    cancel, eq, partner_apply, inv_eq_iff_eq_inv]

/-- A shared partner belongs to the origin or to the cube roots of one. -/
theorem shared_cube {z : K} (h : partner K z = z+1) : z = 0 ∨ z^3 = 1 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  by_cases hp : z+1 = 0
  · have hn : z = 1 := (eq_neg_of_add_eq_zero_left hp).trans CharTwo.neg_one_eq_one
    rw [hn, one_pow]
  rw [partner_apply, inv_eq_iff_eq_inv] at h
  field_simp at h
  have quad : z^2 + z + 1 = 0 := by linear_combination h
  linear_combination (z-1)*quad

variable [Fintype K] [DecidableEq K] {n : ℕ} (hK : Fintype.card K = 2^n) [Module (ZMod 2) K]
local notation "X" => (phase hK (e^2) id)

/-- Trace one makes translation by one negate the normalized character. -/
theorem scale_flip (he : Gold.tr n e = 1) (z : K) : X (z+1) = -X z := by
  have one : Even.psi hK (e^2) = -1 := by simp [Even.psi_eq, Gold.tr_sq hK, he]
  simp [phase, mul_add, Even.psi_add, one]

include hK in
/-- At most four original tag values have the same prescribed gap in both words. -/
theorem scaled_gaps (hn : n ≠ 0) (he : e ≠ 0) :
    #{x | scaledInv (pow_ne_zero 2 he) x + scaledInv (pow_ne_zero 2 he) (x+e) = e} ≤ 4 :=
  scaled_count hK hn (pow_ne_zero 2 he) he e

end KeyAlternating.CompactOdd
