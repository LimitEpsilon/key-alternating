import KeyAlternating.Compact.Multiplier

/-!
# The even bit exchange and the scaled inverse

With a scaled inverse as the tag, the required Walsh entry is one plus a
Kloosterman sum. The entry determines the even target. The public linear map in the even
case exchanges the two distinguished bits.
-/

open Finset Module

namespace KeyAlternating.CompactMultiplier

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {n : ℕ} (hK : Fintype.card K = 2^n)

local notation "r" => (Fintype.card K : ℝ)

/-- The binary Kloosterman sum, excluding the origin. -/
noncomputable def kloosterman (t : K) : ℝ :=
  ∑ x ∈ univ.erase 0, (Even.psi hK (x + t*x⁻¹) : ℝ)

/-- The substitution `x = e*v` leaves a single extra term at the origin. -/
theorem amplitude_scaled (d : Unit ≃+ Dual (ZMod 2) Unit) {e b : K} (he : e ≠ 0)
    (hb : b ≠ 0) :
    tagAmplitude hK d (scaledInv hb) (fun _ => 0) 0 e e = 1 + kloosterman hK (e^2*b) := by
  let f := fun x : K => (Even.psi hK (x + e^2*b*x⁻¹) : ℝ)
  have eq (v : K) : e * (b * v⁻¹) + e*v = e*v + e^2*b*(e*v)⁻¹ := by
    rw [mul_inv]
    calc
      _ = e*v + (e*e⁻¹)*(e*(b*v⁻¹)) := by rw [mul_inv_cancel₀ he, one_mul, add_comm]
      _ = _ := by ring
  calc
    _ = ∑ v, f (e*v) := by
      refine sum_congr rfl fun v _ => ?_
      simp only [map_zero, show chi 0 = 1 by rfl, Int.cast_one, one_mul]
      change (Even.psi hK (e * (b * v⁻¹) + e*v) : ℝ) = _
      rw [eq]
    _ = ∑ x, f x := Equiv.sum_comp (Equiv.mulLeft₀ e he) f
    _ = _ := by
      rw [← add_sum_erase univ f (mem_univ 0)]
      have h0 : f 0 = 1 := by simp [f, Even.psi, chi]
      rw [h0]
      rfl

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
