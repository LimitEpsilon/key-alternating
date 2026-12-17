import KeyAlternating.Compact.EvenTransfer
import KeyAlternating.Compact.OddOrbit

/-!
# A single local cutoff for even widths

The orbit calculation supplies the tag permutation and the correlation.
No hypothesis about the range of a character sum is needed.
-/

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) {s : ℝ}

/-- The same cutoff and data parameters work for every starting difference and every step. -/
theorem even_orbit (hn : 2 ≤ n) (rank : K ≃ Fin (Fintype.card K)) (hs : 100 ≤ s)
    (hsq : s^2 = Fintype.card K)
    (bound : let B := jointConstant 2 Unit 20 4
             threshold 2 1 (Update.constant B) (16*B) < s) :
    ∃ (e : K) (he : e ≠ 0) (c : SwitchCut K) (ht : Gold.tr n e = 1),
      EvenMixesWith hK (by omega) (conjTag (orbitSwitch rank (phase hK (e^2) id) c) he) ht 20 := by
  obtain ⟨e,c,ht,_,_,small,_,_,W⟩ := choose_orbit hK (by omega) rank hs hsq
  have he : e ≠ 0 := by intro h; simp [h, Gold.tr_zero] at ht
  refine ⟨e,he,c,ht,even_of_switch hK hn (by linarith) hsq bound _ he ht ?_ W⟩
  exact small.trans (by linarith)

end KeyAlternating.CompactOdd
