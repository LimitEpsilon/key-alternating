import KeyAlternating.Compact.OddOrbitDefs
import KeyAlternating.Compact.OddBitRule

/-!
# Evaluating a single input

The existence proofs count large finite sets. Neither evaluation rule
requires storing or searching those sets. A switch compares ranks in
a six-word orbit. The bit test ranges over eight fixed slots.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (rank : K ≃ Fin (Fintype.card K)) (X T : K → ℝ)

/-- The two incident products agree and the partners are distinct. -/
def maySwitch (b : Bool) (z : K) : Prop :=
  X z * X z⁻¹ = pm b ∧ X (z+1) * X (z+1)⁻¹ = pm b ∧ z+1 ≠ partner K z

/-- Only the candidate's orbit is needed to decide which word marks a switch. -/
def isMarker (cut : SwitchCut K) (z : K) : Prop :=
  maySwitch X cut.1 z ∧
    (∀ w ∈ six z, maySwitch X cut.1 w → rank z ≤ rank w) ∧ (rank z).val < cut.2.val

theorem switch_local (cut : SwitchCut K) (z : K) :
    orbitSwitch rank X cut z =
      open Classical in
      if isMarker rank X cut z ∨ isMarker rank X cut (z+1) then z+1 else z := by
  have h (w : K) : w ∈ switchSites rank X cut ↔ isMarker rank X cut w := by
    simp only [switchSites, markers, eligible, mem_filter, mem_univ, true_and, isMarker,
      maySwitch, and_assoc]
  classical
  simp only [orbitSwitch, switches_apply, mem_endpoints, h]

omit [CharP K 2] in
/-- The flip at a word depends just on the local signs and one rank comparison per slot. -/
theorem bit_local (c : Cuts K) (z : K) :
    z ∈ sites rank X T c ↔ ∃ w : Slot,
      X z = pm w.1 ∧ X z⁻¹ = pm w.2.1 ∧ X (z+1)⁻¹ = pm (w.1 ^^ w.2.1) ∧
      T z = pm (c w).1 ∧ T (z+1) = pm (fwd w) ∧ T (partner K z) = pm (rev w) ∧
      (rank z).val < (c w).2.val := by
  simp only [sites, mem_biUnion, batch, candidates, profile, mem_filter, mem_univ, true_and,
    and_assoc]

end KeyAlternating.CompactOdd
