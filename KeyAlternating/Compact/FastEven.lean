import KeyAlternating.Compact.EvenTransfer

/-!
# The even construction with unchanged inversion

The same single-value condition works in both parities. In even width
there is no bit to correct and hence no cutoff.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) {s : ℝ}

/-- A single binary Kloosterman value yields a linear description without tag edits. -/
theorem even_of_kloosterman (hn : 3 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = Fintype.card K)
    (bound : let B := jointConstant 2 Unit 20 4
             threshold 2 1 (Update.constant B) (16*B) < s)
    (value : OddValue hK s) :
    ∃ (e : K) (he : e ≠ 0) (ht : Gold.tr n e = 1),
      EvenMixesWith hK (by omega) (scaledInv (pow_ne_zero 2 he)) ht 20 := by
  obtain ⟨e,ht,W⟩ := choose_scale hK hn value
  have he : e ≠ 0 := by intro h; simp [h,Gold.tr_zero] at ht
  let S := Equiv.refl K
  have small : (#{z | S z ≠ z} : ℝ) ≤ 10*s := by simp [S]; linarith
  have mix := even_of_switch hK (by omega) hs hsq bound S he ht small W
  have eq : conjTag S he = scaledInv (pow_ne_zero 2 he) := conjTag_refl he
  rw [eq] at mix
  exact ⟨e,he,ht,mix⟩

end KeyAlternating.CompactOdd
