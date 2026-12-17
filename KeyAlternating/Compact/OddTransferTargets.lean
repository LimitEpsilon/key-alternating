import KeyAlternating.Compact.Partners
import KeyAlternating.DecayProfile
import KeyAlternating.Multiplier

/-!
# Hypotheses for the odd-width transfer

The preliminary cubic sign may have a linear factor. At the shared gaps the
two bit channels must cancel, while each channel may have up to four terms.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s L D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

/-- The initial sign is a cubic trace times a linear character. -/
structure Changes (s L : ℝ) : Prop where
  sites : ∃ (S : Finset K) (a γ u : K), a ≠ 0 ∧ γ ≠ 0 ∧ (#S : ℝ) ≤ L*s ∧
    ∀ b x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 →
      channelSign d g b x = (Even.psi hK (u*x) : ℝ) * cubic hK γ x)

/-- The five tag amplitudes and the forward and reverse triples. -/
structure Targets (s D : ℝ) : Prop where
  gaps : #{x | F x + F (x+e) = e} ≤ 4
  flip : ∀ x, F x + F (x+e) = e → d bit (g x + g (x+e)) = 1
  entry₀ : |tagAmplitude hK d F g 0 e e - s| ≤ D
  entry₁ : ∀ i, i = 0 ∨ i = e → ∀ j, j = 0 ∨ j = e → |tagAmplitude hK d F g bit i j - s| ≤ D
  row₀ : |forward d hK F g 0 e e - s| ≤ D
  row₁ : ∀ i, i = 0 ∨ i = e → |forward d hK F g bit e i - s| ≤ D
  col₀ : |backward d hK F g 0 e e - s| ≤ D
  col₁ : |backward d hK F g bit e 0 - s/2| ≤ D
  col₂ : |backward d hK F g bit e e + s/2| ≤ D

end KeyAlternating.CompactOdd
