import KeyAlternating.Directions

/-!
# Scaling the direction rows

Scaling both inputs by a nonzero scalar multiplies their output difference
by a common nonzero factor. This leaves its direction unchanged. Horizontal
input differences always give the vertical output direction.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K]

/-- Direction is unchanged by nonzero rescaling, including on the horizontal line. -/
theorem direction_smul {t : K} (ht : t ≠ 0) (a : K × K) :
    direction (t • a) = direction a := by
  simp [direction, ht, mul_div_mul_left _ _ ht]

variable [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

/-- Dividing the row sum by the number of translations gives the kernel expectation. -/
theorem directionRow_kernel (P : Equiv.Perm (K × K)) (a : K × K) (X : Option K → ℝ) :
    directionRow P a X = q^2 * ∑ b, kernel P a b * X (direction b) := by
  unfold kernel directionRow
  rw [sum_law_mul _ (fun b => X (direction b)), Fintype.card_prod, Nat.cast_mul, ← sq,
    mul_div_cancel₀ _ (by positivity)]

/-- For a multiplicative permutation, a nonzero rescaling of the input
difference permutes the translations without changing the output directions. -/
theorem directionRow_scale (f : Equiv.Perm K) (hf : f 0 = 0)
    (hm : ∀ t x, f (t*x) = f t * f x) {κ : K} (hκ : κ ≠ 0) (c : K)
    (a : K × K) (X : Option K → ℝ) {t : K} (ht : t ≠ 0) :
    directionRow (perm f hf hκ c) (t • a) X = directionRow (perm f hf hκ c) a X := by
  have hft : f t ≠ 0 := hf ▸ f.injective.ne ht
  have h (z : K × K) : perm f hf hκ c (t • z) = f t • perm f hf hκ c z :=
    scale f hf hκ c hm t z.1 z.2
  unfold directionRow
  rw [← Equiv.sum_comp (Equiv.smulRight (β := K × K) ht)]
  simp only [Equiv.smulRight_apply, ← smul_add, h, ← smul_sub, direction_smul hft]

/-- Every nonzero horizontal input difference has the same vertical row. -/
theorem directionRow_horizontal (f : Equiv.Perm K) (hf : f 0 = 0)
    {κ : K} (hκ : κ ≠ 0) (c : K) {a : K × K} (ha : a ≠ 0) (hy : a.2 = 0)
    (X : Option K → ℝ) :
    directionRow (perm f hf hκ c) a X = q^2 * X (some 0) := by
  let P := perm f hf hκ c
  have point (z : K × K) : direction (P (z+a) - P z) = some 0 := by
    have h₁ : (P (z+a) - P z).1 = 0 := (vertical_iff f hf hκ c z a).mpr hy
    have h₂ : (P (z+a) - P z).2 ≠ 0 := by
      intro e
      have h := sub_eq_zero.mp (Prod.ext h₁ e : P (z+a) - P z = 0)
      exact ha (add_eq_left.mp (P.injective h))
    rw [direction, ite_eq_right h₂, h₁, zero_div]
  change directionRow P a X = _
  simp only [directionRow, point, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul,
    Nat.cast_mul, sq]

end KeyAlternating.Homogeneous
