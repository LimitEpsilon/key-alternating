import KeyAlternating.Targets
import KeyAlternating.Perturbation

/-!
# Component estimates from tag data

The bounds are uniform over the linear map and the offset on the data word.
The two compositions of the tests with the data maps still depend on these choices.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) (C : Channels K I) {s L D B : ℝ}
local notation "r" => (Fintype.card K : ℝ)
local notation "ℓ" => (traceDual hK hn e)

/-- A bound on the number of sites where the tag permutation or the bit changed. -/
structure Changes (s L : ℝ) : Prop where
  sites : ∃ (S : Finset K) (a γ : K), a ≠ 0 ∧ γ ≠ 0 ∧ (#S : ℝ) ≤ L*s ∧
    ∀ b x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x = cubic hK γ x)

theorem components_even (hl : Fintype.card I = 1) (he : ℓ e = 1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D)
    (sites : Changes hK d F g s L) (entry : |tagAmplitude hK d F g 0 e e - s| ≤ D)
    (hb : componentConstant L (6*tolerance D+6) ≤ B) :
    (system hK d F g ℓ e bit s C evenMap evenInput evenOutput).Components B (1/s) := by
  obtain ⟨S,a,γ,ha,hγ,hS,same⟩ := sites.sites
  have hp : 1 ≤ tolerance D := by unfold tolerance; nlinarith
  have hrow := (kernel_entry hK d F g hs hsq hd entry).1
  exact system_components hK hn d F g ℓ e bit s C evenMap evenInput evenOutput he hs hsq
    even_reads (by funext i; fin_cases i <;> simp [evenMap]) leading_lipschitz_even
    S ha hγ same hS (by linarith) hb
    (perturb_even hK d F g ℓ e bit C hl he (by linarith) hsq (bitSign_trace hK hn e) hp hrow)

theorem components_odd (hl : Fintype.card I = 2) (hbit : bit ≠ 0) (he : ℓ e = 1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D)
    (sites : Changes hK d F g s L) (t : OddTargets hK d F g e bit s D)
    (hb : componentConstant L (6*(3*tolerance D)+6) ≤ B) :
    (system hK d F g ℓ e bit s C oddMap oddInput (oddOutput bit)).Components B (1/s) := by
  obtain ⟨S,a,γ,ha,hγ,hS,same⟩ := sites.sites
  have hp : 1 ≤ 3*tolerance D := by unfold tolerance; nlinarith
  have hχ : Even.psi hK (e*e) = -1 := by
    change chi (traceDual hK hn e e) = -1
    rw [he]
    decide
  have rows := rows_of_targets hK hn d F g e bit hχ hs hsq hd t
  exact system_components hK hn d F g ℓ e bit s C oddMap oddInput (oddOutput bit) he hs hsq
    odd_reads (by funext i; fin_cases i <;> simp [oddMap]) leading_lipschitz_odd
    S ha hγ same hS (by linarith) hb
    (perturb_odd hK hn d F g ℓ e bit C hl hbit he (by linarith) hsq
      (bitSign_trace hK hn e) hp rows)

end KeyAlternating.Fast
