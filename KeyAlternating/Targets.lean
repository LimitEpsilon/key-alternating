import KeyAlternating.ErrorRows

/-!
# From sign sums to the leading coefficients

The tolerances in the sign sums are absolute constants.
After normalization each coefficient has error at most a constant divided by the square root of the word count.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

/-- The unnormalized Walsh coefficient of one channel of the tag permutation. -/
noncomputable def tagAmplitude (b : I) (i j : K) :=
  ∑ v, (chi (d b (g v)) : ℝ) * Even.psi hK (i * F v + j*v)

def tolerance (D : ℝ) := 1+D*(2+D)

lemma kernel_entry (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D) {b : I} {i j : K}
    (h : |tagAmplitude hK d F g b i j - s| ≤ D) :
    |r * tagKernel d hK F g b i j - 1| ≤ tolerance D * (1/s) ∧
    |r * tagKernel d hK F g b i j| ≤ tolerance D := by
  have p := scaled_entry hs h
  rw [hsq] at p
  have hs' : 0 < s := by linarith
  have hu : D*(2+D)/s ≤ D*(2+D) := div_le_self (by positivity) hs
  change |r * (tagAmplitude hK d F g b i j / r)^2 - 1| ≤ _ ∧
    |r * (tagAmplitude hK d F g b i j / r)^2| ≤ _
  unfold tolerance
  constructor
  · rw [← div_eq_mul_one_div]
    exact p.trans (div_le_div_of_nonneg_right (by linarith) hs'.le)
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp p]

end KeyAlternating.Fast
