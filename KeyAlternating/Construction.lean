import KeyAlternating.Family
import KeyAlternating.Threshold

/-!
# The construction from the tag and bit

The bounds depend on the number of changes and the tolerances in the sign sums.
The same data map and offset work for every starting difference and every step.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

/-- An upper bound on the component norms and the means of the test rows. -/
noncomputable def arrayConstant (L D : ℝ) :=
  max (componentConstant L (6*(3*tolerance D)+6)) (20*tolerance D)

/-- The joint bound on the components and the two returns. -/
noncomputable def jointConstant (m : ℕ) (I : Type*) [Fintype I] (L D : ℝ) :=
  let A := arrayConstant L D
  max A (returnConstant (Fin m) (TestIndex I) I ((A^2)^2))

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (hd : ∀ i x, d i x = d x i)
    (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) (he : traceDual hK hn e e = 1) {a : K} (ha : a ≠ 0)
    {s L D : ℝ}
local notation "r" => (Fintype.card K : ℝ)
local notation "ℓ" => (traceDual hK hn e)
local notation "P" => family hK hn d hd F g e bit he ha

/-- Select the common data parameters, retaining the polynomial witness. -/
lemma select_family_polynomial {m : ℕ} (main : (Fin m → ℝ) → (Fin m → ℝ))
    (read : (Fin m → ℝ) → Input I) (write : Output I → Fin m → ℝ)
    (hread : ReadsAdd read)
    (hn' : 2 ≤ n) (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D)
    (h₁ : ℓ a = 0) (sel : Selected hK d F g e bit s (4*tolerance D))
    (components : ∀ (C : Channels K I) B, arrayConstant L D ≤ B →
      (system hK d F g ℓ e bit s C main read write).Components B (1/s)) :
    ∃ k B, UsesDataMap B ∧ (system hK d F g ℓ e bit s (P k B) main read write).Bounds
      (jointConstant m I L D) (1/s) := by
  have ht : 1 ≤ tolerance D := by unfold tolerance; nlinarith
  have hA : 20*tolerance D ≤ arrayConstant L D := le_max_right _ _
  have hne : a ≠ e := by intro h; rw [h,he] at h₁; exact one_ne_zero h₁
  let C := P 0 (AddEquiv.refl K)
  refine select_system hK d F g ℓ e bit s read C main write hn' (by linarith) hsq hread P
    (family_move hK hn d hd F g e bit he ha) (components C _ le_rfl) ?_ (le_max_right _ _)
    (fun k B => components _ _ (le_max_left _ _))
  intro b
  refine (tests_flat hK hn d F g ℓ e bit he (bitSign_trace hK hn e) _
    (orthogonal_half hK hn e ha hne) hs hsq (by linarith) sel b).trans ?_
  nlinarith

lemma joint_large (m : ℕ) (I : Type*) [Fintype I] (L D : ℝ) (hd : 1 ≤ D) :
    let B := jointConstant m I L D
    1 ≤ Update.constant B ∧ 0 < 16*B := by
  have big : 1 ≤ jointConstant m I L D := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    unfold tolerance
    nlinarith
  exact ⟨big.trans ((le_max_left _ _).trans (le_max_left _ _)), by linarith⟩

end KeyAlternating.Fast
