import KeyAlternating.Compact.OddProfilesDefs

/-!
# The eight grouped odd-width sums

The reverse group is indexed by the negative of the product on the edge.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] (X T : K → ℝ)

/-- Four signed sums, grouped by the two word signs. -/
noncomputable def cellSum (i j : Bool) : ℝ :=
  ∑ z, if X z = pm i ∧ X z⁻¹ = pm j then T z else 0

/-- The two forward-edge sums, grouped by the product of output signs. -/
noncomputable def outSum (i : Bool) : ℝ :=
  ∑ z, if X z⁻¹ * X (z+1)⁻¹ = pm i then T z * T (z+1) else 0

/-- The two reverse-edge sums, grouped by minus the product of input signs. -/
noncomputable def inSum (j : Bool) : ℝ :=
  ∑ z, if -(X z * X (partner K z)) = pm j then T z * T (partner K z) else 0

end KeyAlternating.CompactOdd
