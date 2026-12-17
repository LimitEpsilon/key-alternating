import KeyAlternating.Compact.OddOrbitSwitch
import KeyAlternating.Compact.OddCutoff

/-!
# A single local cutoff for the switch locations

Inversion and translation preserve a set of at most six words. Choose
the first eligible word in this set, then test its rank against the cutoff.
Evaluating the resulting permutation inspects only a bounded number of words.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

abbrev SwitchCut (K : Type*) [Fintype K] := Bool × Fin (Fintype.card K + 1)

variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

/-- The orbit under inversion and translation by one, including the short orbits. -/
def six (z : K) : Finset K := {z,z+1,z⁻¹,z⁻¹+1,(z+1)⁻¹,(z+1)⁻¹+1}

variable [Fintype K] (rank : K ≃ Fin (Fintype.card K)) (X : K → ℝ)

/-- The two incident inversion products have the desired sign. Shared edges are excluded. -/
noncomputable def eligible (b : Bool) : Finset K :=
  univ.filter fun z => X z * X z⁻¹ = pm b ∧ X (z+1) * X (z+1)⁻¹ = pm b ∧
    z+1 ≠ partner K z

/-- Retain the least-ranked eligible marker on each orbit. -/
noncomputable def markers (b : Bool) : Finset K :=
  (eligible X b).filter fun z => ∀ w ∈ six z, w ∈ eligible X b → rank z ≤ rank w

noncomputable def switchSites (c : SwitchCut K) : Finset K :=
  (markers rank X c.1).filter fun z => (rank z).val < c.2.val

/-- A sign and a rank cutoff specify the involution completely. -/
noncomputable def orbitSwitch (c : SwitchCut K) : Equiv.Perm K :=
  switches (switchSites rank X c)

end KeyAlternating.CompactOdd
