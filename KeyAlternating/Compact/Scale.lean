import KeyAlternating.DecayProfile
import KeyAlternating.Multiplier

/-!
# The bit exchange in even dimension
-/

open Finset Module

namespace KeyAlternating.CompactMultiplier

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {n : ℕ} (hK : Fintype.card K = 2^n)

variable [Module (ZMod 2) K]

private noncomputable def unitDual : Unit ≃+ Dual (ZMod 2) Unit :=
  (Module.finBasis (ZMod 2) Unit).toDualEquiv.toAddEquiv

private lemma trace_one (hn : n ≠ 0) {e : K} (he : Gold.tr n e = 1) :
    traceDual hK hn e e = 1 := by
  simp [traceDual_apply, Gold.trForm, ← sq, Gold.tr_sq hK, he]

/-- Transpose the mask exchange for the trace-one word `e`. -/
noncomputable def evenOrder (hn : n ≠ 0) {e : K} (he : Gold.tr n e = 1) :
    (K × K × Unit) ≃+ (K × K × Unit) :=
  let t := traceDual hK hn
  transposeMap (pairDual t (pairDual t unitDual)) (masks (t e) e 0 (trace_one hK hn he))

end KeyAlternating.CompactMultiplier
