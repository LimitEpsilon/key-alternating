import KeyAlternating.Compact.FastOdd
import KeyAlternating.Compact.Targets
import KeyAlternating.Compact.OddOrbit

/-!
# Odd widths without a Kloosterman value hypothesis

One signed cutoff changes the coordinates of inversion. This choice
commutes with translation by one. The other eight cutoffs control the bit.
The word ordering is arbitrary and fixed before making any choices.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast CompactMultiplier

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (rank : K ≃ Fin (Fintype.card K))
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (bit : I) {s : ℝ}

local notation "r" => (Fintype.card K : ℝ)

/-- Nine signed cutoffs suffice unconditionally. The same public permutation
works at every positive step and for every nonzero starting difference. -/
theorem fast_switched_odd (hn' : 2 ≤ n) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hs : 10^9 ≤ s) (hsq : s^2 = r)
    (bound : let B := jointConstant 6 I 2000020 32
             threshold 5 2 (Update.constant B) (16*B) < s) :
    ∃ (e γ : K) (he : e ≠ 0) (ht : Gold.tr n e = 1) (cut : SwitchCut K) (c : Cuts K),
      let S := orbitSwitch rank (phase hK (e^2) id) cut
      γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      MixesWith hK hn d bit (conjTag S he)
        (bitRule hK rank (conjSign hK e S) bit (conjInput S he) γ c)
        e (trace_one hK hn ht) 2000020 := by
  obtain ⟨e,cut,ht,shift,zero,few,_,_,W⟩ := choose_orbit hK hn rank (by linarith) hsq
  have he : e ≠ 0 := by intro h; simp [h,Gold.tr_zero] at ht
  let S := orbitSwitch rank (phase hK (e^2) id) cut
  obtain ⟨γ,c,hγ,htr,mix⟩ :=
    at_switch hK hn rank d bit hn' hl hbit hs hsq bound he ht S shift zero few W
  exact ⟨e,γ,he,ht,cut,c,hγ,htr,mix⟩

end KeyAlternating.CompactOdd
