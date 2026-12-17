import KeyAlternating.Family
import KeyAlternating.Threshold
import KeyAlternating.RepeatedTV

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

lemma select_family {m : ℕ} (main : (Fin m → ℝ) → (Fin m → ℝ))
    (read : (Fin m → ℝ) → Input I) (write : Output I → Fin m → ℝ)
    (hread : ReadsAdd read)
    (hn' : 2 ≤ n) (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D)
    (h₁ : ℓ a = 0) (sel : Selected hK d F g e bit s (4*tolerance D))
    (components : ∀ (C : Channels K I) B, arrayConstant L D ≤ B →
      (system hK d F g ℓ e bit s C main read write).Components B (1/s)) :
    ∃ k B, (system hK d F g ℓ e bit s (P k B) main read write).Bounds
      (jointConstant m I L D) (1/s) := by
  obtain ⟨k,B,_,h⟩ := select_family_polynomial hK hn d hd F g e bit he ha main read write
    hread hn' hs hsq hc h₁ sel components
  exact ⟨k,B,h⟩

/-- A witness for the displayed permutation formula, including the nonzero multiplier tag. -/
def IsRepeated (R : Equiv.Perm (K × K × I)) : Prop :=
  ∃ (U : Equiv.Perm K) (v : K → I) (A : K ≃+ K) (a : K) (ha : a ≠ 0) (c : K)
    (L : (K × K × I) ≃+ (K × K × I)), R = repeated U v A ha c L

/-- A change in the data word alone gives a large statistical distance after one step. -/
theorem IsRepeated.worst_one {R : Equiv.Perm (K × K × I)} (h : IsRepeated R) :
    1 - 1/r ≤ worst R 1 := by
  obtain ⟨U,v,A,a,ha,c,L,rfl⟩ := h
  exact repeated_worst_one U v A ha c L

lemma family_repeated (k : K) (B : K ≃+ K) : IsRepeated (P k B).P :=
  ⟨F,g,transposeMap (traceDual hK hn) B,a,ha,transposeMap (traceDual hK hn) B k,
    transposeMap (pairDual (traceDual hK hn) (pairDual (traceDual hK hn) d))
      (masks (traceDual hK hn e) e bit he),rfl⟩

include he
/-- The even construction needs one Walsh sum close to the square root of the word count. -/
theorem construct_even_repeated (hl : Fintype.card I = 1) (hn' : 2 ≤ n)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (entry : |tagAmplitude hK d F g 0 e e - s| ≤ D) :
    let B := jointConstant 2 I L D
    ∃ R : Equiv.Perm (K × K × I), IsRepeated R ∧ (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R evenMap (Update.constant B) (16*B) r s 1 := by
  have small : |tagCorrelation ℓ F| < r-4 := by
    rw [← amplitude_zero hK hn d F g e, abs_lt]
    constructor <;> linarith [abs_le.mp entry]
  obtain ⟨a,ha,h₁,h₂⟩ := choose_tag _ he F small
  obtain ⟨hd,bit,flip⟩ := bit_choice (show Fintype.card I ≤ 2 by omega) d
  have sel := selected_even hK hn d F g e bit hl he hs hsq hc entry
  have hA : componentConstant L (6*tolerance D+6) ≤ arrayConstant L D := by
    refine le_trans ?_ (le_max_left _ _)
    have ht : 1 ≤ tolerance D := by unfold tolerance; nlinarith
    unfold componentConstant
    linarith
  obtain ⟨k,B,hb⟩ := select_family hK hn d hd F g e bit he ha evenMap evenInput evenOutput
    even_add hn' hs hsq hc h₁ sel (fun C _ h =>
      components_even hK hn d F g e bit C hl he hs hsq hc sites entry (hA.trans h))
  have ord := family_order hK hn d hd F g e bit he ha h₁ h₂ flip k B
  exact ⟨_,family_repeated hK hn d hd F g e bit he ha k B,
    fun _ => family_factor hK hn d hd F g e bit he ha k B,
    concrete_even hK d F g ℓ e bit s _ hs hsq hl he ord rfl hb⟩

/-- The bit channel in odd dimension uses the additional sign sums and autocorrelations. -/
theorem construct_odd_repeated (hl : Fintype.card I = 2) (hbit : bit ≠ 0) (hn' : 2 ≤ n)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (t : OddTargets hK d F g e bit s D) :
    let B := jointConstant 6 I L D
    ∃ R : Equiv.Perm (K × K × I), IsRepeated R ∧ (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R oddMap (Update.constant B) (16*B) r s 2 := by
  have small : |tagCorrelation ℓ F| < r-4 := by
    rw [← amplitude_zero hK hn d F g e, abs_lt]
    constructor <;> linarith [abs_le.mp t.entry₀]
  obtain ⟨a,ha,h₁,h₂⟩ := choose_tag _ he F small
  obtain ⟨hd,bit',flip⟩ := bit_choice (show Fintype.card I ≤ 2 by omega) d
  obtain ⟨_,all⟩ := bit_cases bit' hl flip
  have eq := (all bit).resolve_left hbit
  subst bit'
  have sel := selected_odd hK hn d F g e bit he all hs hsq hc t
  obtain ⟨k,B,hb⟩ := select_family hK hn d hd F g e bit he ha oddMap oddInput (oddOutput bit)
    odd_add hn' hs hsq hc h₁ sel (fun C _ h =>
      components_odd hK hn d F g e bit C hl hbit he hs hsq hc sites t ((le_max_left _ _).trans h))
  have ord := family_order hK hn d hd F g e bit he ha h₁ h₂ flip k B
  exact ⟨_,family_repeated hK hn d hd F g e bit he ha k B,
    fun _ => family_factor hK hn d hd F g e bit he ha k B,
    concrete_odd hK d F g ℓ e bit s _ hs hsq hl he ord rfl hb⟩

/-- The even construction gives estimates along the orbit of every nonzero difference. -/
theorem construct_even (hl : Fintype.card I = 1) (hn' : 2 ≤ n)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (entry : |tagAmplitude hK d F g 0 e e - s| ≤ D) :
    let B := jointConstant 2 I L D
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R evenMap (Update.constant B) (16*B) r s 1 := by
  obtain ⟨R,_,rest⟩ := construct_even_repeated hK hn d F g e he hl hn' hs hsq hc large sites entry
  exact ⟨R,rest⟩

/-- The odd construction gives the corresponding estimates with the extra bit. -/
theorem construct_odd (hl : Fintype.card I = 2) (hbit : bit ≠ 0) (hn' : 2 ≤ n)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (t : OddTargets hK d F g e bit s D) :
    let B := jointConstant 6 I L D
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R oddMap (Update.constant B) (16*B) r s 2 := by
  obtain ⟨R,_,rest⟩ :=
    construct_odd_repeated hK hn d F g e bit he hl hbit hn' hs hsq hc large sites t
  exact ⟨R,rest⟩

end KeyAlternating.Fast
