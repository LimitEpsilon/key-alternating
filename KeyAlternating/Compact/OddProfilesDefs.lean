import KeyAlternating.Compact.Partners
import KeyAlternating.PatternSums

/-!
# The six signs at an odd-width tag

The last three signs are the initial bit at the tag and its two partners.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K]

/-- Sites with the prescribed three word signs and three bit signs. -/
noncomputable def profile (X T : K → ℝ) (i j k t u v : Bool) : Finset K :=
  univ.filter fun z => X z = pm i ∧ X z⁻¹ = pm j ∧ X (z+1)⁻¹ = pm k ∧
    T z = pm t ∧ T (z+1) = pm u ∧ T (partner K z) = pm v

/-- Each of the 64 patterns occurs within a constant times the square root of the field size. -/
def Profiles (X T : K → ℝ) (s : ℝ) : Prop :=
  ∀ i j k t u v, |64*(#(profile X T i j k t u v) : ℝ) - Fintype.card K| ≤ 10000*s

end KeyAlternating.CompactOdd
