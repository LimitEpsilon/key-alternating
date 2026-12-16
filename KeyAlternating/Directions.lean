import KeyAlternating.FiberEnergy

/-!
# Directions of two-word differences

The direction of (x,y) is x/y for y nonzero. The horizontal direction is
represented by `none`. The parametrization z ↦ (κ,z) covers all directions
except the vertical one when κ is nonzero.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K]

/-- The direction map, extended to zero by the horizontal direction. -/
def direction (a : K × K) : Option K := if a.2 = 0 then none else some (a.1/a.2)

/-- The direction of (κ,z), including the horizontal direction at z = 0. -/
def slope (κ z : K) : Option K := direction (κ,z)

variable [Fintype K]

/-- Sum a test of the output direction over all translations of an input pair. -/
def directionRow (P : Equiv.Perm (K × K)) (a : K × K) (X : Option K → ℝ) : ℝ :=
  ∑ z, X (direction (P (z+a) - P z))

/-- The centered indicator of the horizontal direction, scaled by the direction count. -/
def spike : Option K → ℝ
  | none => Fintype.card K
  | some _ => -1

/-- The correction to the rank-one operator, in terms of the centered fiber counts. -/
noncomputable def perturb (H : K → ℝ) (κ : K) (X : Option K → ℝ) : Option K → ℝ
  | none => 0
  | some u => 2 / (Fintype.card K : ℝ) * ∑ z, H (u+z) * X (slope κ z)

/-- The normalized transition on centered direction functions. -/
noncomputable def directionStep (H : K → ℝ) (κ : K) (X : Option K → ℝ) (u : Option K) : ℝ :=
  spike u * X (some 0) + perturb H κ X u

end KeyAlternating.Homogeneous
