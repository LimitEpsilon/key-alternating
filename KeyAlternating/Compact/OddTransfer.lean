import KeyAlternating.Compact.Selection
import KeyAlternating.Compact.OddTransferNorm
import KeyAlternating.Compact.OddTransferError
import KeyAlternating.Compact.OddTransferTests

/-!
# Fast mixing from the compact odd-width sign targets

The simultaneous choice of the data map and offset uses the same return
bounds as the two-word construction. The new signed row only changes
the leading map, whose fifth power still vanishes.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast CompactMultiplier

private lemma leading_smul (t : ℝ) (v : Fin 6 → ℝ) : leading (t • v) = t • leading v := by
  funext i
  by_cases hi : i = 4
  · simp [hi, leading]
    ring
  simp only [leading, Function.update_of_ne hi, Pi.smul_apply, odd_smul]

section Orbit

variable {K I Y : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]
    [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I] [NormedAddCommGroup Y]
local notation "r" => (Fintype.card K : ℝ)
variable (e : K) (bit : I) (ℓ : Dual (ZMod 2) K) (C : Channels K I) {s : ℝ}

private lemma track (F : Update (Fin 6 → ℝ) Y (ArraySpace K I × ArraySpace K I) (ArraySpace K I))
    (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I = 2)
    {D : ℝ} (h : F.Bounds D (1/s)) (hm : F.main = leading)
    (ho : ∀ a, a ≠ 0 → F.Orbit (fun j => oddLead e bit ℓ s (C.state s a j))
      (fun j => (C.state s a j).data s) (fun j => arrayCoord s (C.state s a j).h)) :
    Tracks C.P leading (Update.constant D) (16*D) r s 2 := by
  have hs' : 0 < s := by linarith
  have hz (x : K × K × I) (hx : x ≠ 0) :
      ‖oddLead e bit ℓ s (C.state s x 0)‖ ≤ 4*s^Fintype.card I := by
    rw [hl, hsq]
    have h₁ : 4*s ≤ 4*r := by nlinarith
    have h₂ : 2*s ≤ 4*r := by linarith
    have h₃ : 2*r ≤ 4*r := by linarith
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (C.mean_initial x hx hs').trans h₁
    · exact (C.initial s x hx hs' e bit).2.2.2.trans h₂
    · exact (C.initial s x hx hs' 0 bit).2.2.2.trans h₂
    · exact (C.initial s x hx hs' e 0).2.2.2.trans h₂
    · exact (C.contrast_initial bit ℓ x hx hs').trans h₃
    · exact (C.initial s x hx hs' e 0).1.trans h₃
  have hE (x : K × K × I) (hx : x ≠ 0) (k : ℕ) (b : I) :
      |(C.state s x k).E b| ≤ ‖oddLead e bit ℓ s (C.state s x k)‖ := by
    have h₀ : |(C.state s x k).E 0| ≤ ‖oddLead e bit ℓ s (C.state s x k)‖ :=
      norm_le_pi_norm _ (5 : Fin 6)
    by_cases hb : b = 0
    · rwa [hb]
    have hh : ({b,0} : Finset I) = univ := eq_univ_of_card _ (by simp [hl,hb])
    have hz := C.E_sum (s := s) x hx k
    rw [← hh, sum_pair hb] at hz
    rwa [eq_neg_of_add_eq_zero_left hz, abs_neg]
  simpa only [hl,hm] using C.tracks F (oddLead e bit ℓ s) hs hsq (by omega) h
    (by rw [hm]; exact leading_smul) hz hE ho

end Orbit

section Concrete

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (s : ℝ)
    (C : Channels K I)
local notation "r" => (Fintype.card K : ℝ)

private lemma concrete (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I = 2)
    (he : ℓ e = 1) (ord : C.Ordered ℓ e bit he) (hu : C.U = tagKernel d hK F g)
    {D : ℝ} (bounds :
      (system hK d F g ℓ e bit s C leading oddInput (oddOutput bit)).Bounds D (1/s)) :
    Tracks C.P leading (Update.constant D) (16*D) r s 2 := by
  have hs' : 0 < s := by linarith
  apply track e bit ℓ C _ hs hsq hl bounds rfl
  intro a ha
  exact system_orbit hK d F g ℓ e bit s C leading oddInput (oddOutput bit) hs' hsq he ord hu
    a ha (oddLead e bit ℓ s) (decode_odd ℓ e bit s C hs' hl ord.flip a ha) (fun _ => rfl)

end Concrete

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s L D : ℝ}
local notation "r" => (Fintype.card K : ℝ)
local notation "ℓ" => (traceDual hK hn e)

/-- The transpose of the mask order for the chosen tag and nonzero bit. -/
noncomputable def oddOrder (he : ℓ e = 1) : (K × K × I) ≃+ (K × K × I) :=
  let t := traceDual hK hn
  transposeMap (pairDual t (pairDual t d)) (masks (t e) e bit he)

private lemma bounded (C : Channels K I) {B : ℝ} (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (he : ℓ e = 1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D)
    (sites : Changes hK d F g s L) (t : Targets hK d F g e bit s D)
    (hb : arrayConstant L D ≤ B) :
    (system hK d F g ℓ e bit s C leading oddInput (oddOutput bit)).Components B (1/s) := by
  have hp : 1 ≤ 3*tolerance D := by unfold tolerance; nlinarith
  have hχ : Even.psi hK (e*e) = -1 := by
    change chi (traceDual hK hn e e) = -1
    rw [he]
    decide
  have rows := toRows hK hn d F g e bit hχ hs hsq hd t
  exact components hK hn d F g ℓ e bit s C he hs hsq sites
    (by linarith : 0 ≤ 6*(3*tolerance D)+6) ((le_max_left _ _).trans hb)
    (perturb hK hn d F g ℓ e bit C hl hbit he (by linarith) hsq
      (bitSign_trace hK hn e) hp rows)

private lemma choose_data (hd : ∀ i x, d i x = d x i) (he : ℓ e = 1) {a : K} (ha : a ≠ 0)
    (hl : Fintype.card I = 2) (hbit : bit ≠ 0) (all : ∀ b, b = 0 ∨ b = bit)
    (hn' : 2 ≤ n) (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D) (h₁ : ℓ a = 0)
    (sites : Changes hK d F g s L) (t : Targets hK d F g e bit s D) :
    ∃ k B, CompactSelection.DataMap B ∧
      (system hK d F g ℓ e bit s (family hK hn d hd F g e bit he ha k B)
        leading oddInput (oddOutput bit)).Bounds (jointConstant 6 I L D) (1/s) := by
  have ht : 1 ≤ tolerance D := by unfold tolerance; nlinarith
  have hA : 20*tolerance D ≤ arrayConstant L D := le_max_right _ _
  have hne : a ≠ e := by intro h; rw [h,he] at h₁; exact one_ne_zero h₁
  let P := family hK hn d hd F g e bit he ha
  let C := P 0 (AddEquiv.refl K)
  have sel := toEntries hK hn d F g e bit he all hs hsq hc t
  refine CompactSelection.select_system hK d F g ℓ e bit s oddInput C leading (oddOutput bit)
    hn' (by linarith) hsq odd_add P (family_move hK hn d hd F g e bit he ha)
    (bounded hK hn d F g e bit C hl hbit he hs hsq hc sites t le_rfl) ?_ (le_max_right _ _)
    (fun k B => bounded hK hn d F g e bit _ hl hbit he hs hsq hc sites t (le_max_left _ _))
  intro b
  refine (tests_flat hK hn d F g ℓ e bit he (bitSign_trace hK hn e) _
    (orthogonal_half hK hn e ha hne) hs hsq (by linarith) sel b).trans ?_
  nlinarith

private lemma tracks_of_targets (he : ℓ e = 1) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hn' : 2 ≤ n) (hs : 1 ≤ s) (hsq : s^2 = r)
    (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (t : Targets hK d F g e bit s D) :
    let B := jointConstant 6 I L D
    ∃ (A : K ≃+ K) (a : K) (ha : a ≠ 0) (k : K),
      CompactSelection.CompactAdjoint hK hn A ∧ ℓ a = 0 ∧ ℓ (F 0 + F a) = 0 ∧
      Tracks (repeated F g A ha (A k) (oddOrder hK hn d e bit he)) leading
        (Update.constant B) (16*B) r s 2 := by
  have small : |tagCorrelation ℓ F| < r-4 := by
    rw [← amplitude_zero hK hn d F g e, abs_lt]
    constructor <;> linarith [abs_le.mp t.entry₀]
  obtain ⟨a,ha,h₁,h₂⟩ := choose_tag _ he F small
  obtain ⟨hd,bit',flip⟩ := bit_choice (show Fintype.card I ≤ 2 by omega) d
  obtain ⟨_,all⟩ := bit_cases bit' hl flip
  have eq := (all bit).resolve_left hbit
  subst bit'
  obtain ⟨k,B,hB,hbnd⟩ := choose_data hK hn d F g e bit hd he ha hl hbit all hn'
    hs hsq hc h₁ sites t
  have ord := family_order hK hn d hd F g e bit he ha h₁ h₂ flip k B
  exact ⟨transposeMap (traceDual hK hn) B,a,ha,k,⟨B,hB,rfl⟩,h₁,h₂,
    concrete hK d F g ℓ e bit s _ hs hsq hl he ord rfl hbnd⟩

/-- The very same tag and bit functions realize the nine-step mixing bound. -/
theorem fast_of_targets (he : ℓ e = 1) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hn' : 2 ≤ n) (hs : 1 ≤ s) (hsq : s^2 = r)
    (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (t : Targets hK d F g e bit s D)
    (bound : let B := jointConstant 6 I L D
             threshold 5 2 (Update.constant B) (16*B) < s) :
    let B := jointConstant 6 I L D
    let C := uniformConstant 5 (Update.constant B) (16*B)
    ∃ (A : K ≃+ K) (a : K) (ha : a ≠ 0) (k : K),
      CompactSelection.CompactAdjoint hK hn A ∧ ℓ a = 0 ∧ ℓ (F 0 + F a) = 0 ∧
      FastMixing (hybrid F g A ha (A k) (oddOrder hK hn d e bit he)) r 2 9 C := by
  obtain ⟨A,a,ha,k,hA,h₁,h₂,tr⟩ :=
    tracks_of_targets hK hn d F g e bit he hl hbit hn' hs hsq hc large sites t
  obtain ⟨hc',hd⟩ := joint_large 6 I L D hc
  have hp : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨radius,dist⟩ := fast_bounds _ cancel tr hc' hd (by positivity) hp bound
  refine ⟨A,a,ha,k,hA,h₁,h₂,?_⟩
  rw [fastMixing_hybrid]
  exact fast_profile (m := 5) (l := 2) _ hc' hp hsq
    (fun _ => repeated_factor _ _ _ ha _ _) radius dist

end KeyAlternating.CompactOdd
