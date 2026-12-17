import KeyAlternating.Compact.Channels
import KeyAlternating.Compact.Selection

/-!
# The same switch suffices in even dimension

Only the diagonal correlation is needed. A switch can affect the tag at
either end of an inversion pair, so the number of changes at most doubles.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast CompactMultiplier

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) {s : ℝ} {e : K}

local notation "r" => (Fintype.card K : ℝ)

/-- The switched tag, a data map and offset, and the prescribed exchange of the trace bit. -/
def EvenMixesWith (hn : n ≠ 0) (F : Equiv.Perm K) (ht : Gold.tr n e = 1) (L : ℝ) : Prop :=
  let B := jointConstant 2 Unit L 4
  let C := uniformConstant 2 (Update.constant B) (16*B)
  let ℓ := traceDual hK hn e
  ∃ (A : K ≃+ K) (a : K) (ha : a ≠ 0) (k : K),
    CompactSelection.CompactAdjoint hK hn A ∧ ℓ a = 0 ∧ ℓ (F 0 + F a) = 0 ∧
    FastMixing (hybrid F (fun _ => 0) A ha (A k) (evenOrder hK hn ht)) r 1 6 C

omit [Module (ZMod 2) K] in
private lemma even_changes (d : Unit ≃+ Dual (ZMod 2) Unit) (S : Equiv.Perm K) (he : e ≠ 0)
    (small : (#{z | S z ≠ z} : ℝ) ≤ 10*s) :
    Fast.Changes hK d (conjTag S he) (fun _ => 0) s 20 := by
  obtain ⟨U,bound,off⟩ := conj_support S he small
  refine ⟨U.map (conjInput S he).toEmbedding, e^2, 1, pow_ne_zero _ he, one_ne_zero,
    by simpa using bound, ?_⟩
  intro b x hx
  refine ⟨?_, fun hb => (hb (Subsingleton.elim b 0)).elim⟩
  obtain ⟨z,rfl⟩ := (conjInput S he).surjective x
  have hz : z ∉ U := fun h => hx (mem_map_of_mem (conjInput S he).toEmbedding h)
  exact (off z hz).2

private lemma even_tracks_switch (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r)
    (S : Equiv.Perm K) (he : e ≠ 0) (ht : Gold.tr n e = 1)
    (small : (#{z | S z ≠ z} : ℝ) ≤ 10*s)
    (W : |(∑ z, conjSign hK e S z * conjSign hK e S z⁻¹) - s| ≤ 4) :
    let D := jointConstant 2 Unit 20 4
    let ℓ := traceDual hK (by omega) e
    let F := conjTag S he
    ∃ (A : K ≃+ K) (a : K) (ha : a ≠ 0) (k : K),
      CompactSelection.CompactAdjoint hK (by omega) A ∧ ℓ a = 0 ∧ ℓ (F 0 + F a) = 0 ∧
      Tracks (repeated F (fun _ => 0) A ha (A k) (evenOrder hK (by omega) ht))
        evenMap (Update.constant D) (16*D) r s 1 := by
  have hn' : n ≠ 0 := by omega
  let ℓ := traceDual hK hn' e
  let F := conjTag S he
  let g := fun _ : K => (0 : Unit)
  let d := (Module.finBasis (ZMod 2) Unit).toDualEquiv.toAddEquiv
  have he' : traceDual hK hn' e e = 1 := by
    simp [traceDual_apply, Gold.trForm, ← sq, Gold.tr_sq hK, ht]
  have hl : Fintype.card Unit = 1 := by simp
  have hs' : 1 ≤ s := by linarith
  have hc : (1 : ℝ) ≤ 4 := by norm_num
  have entry : |tagAmplitude hK d F g 0 e e - s| ≤ 4 := by
    rw [conj_amplitude_zero hK d g S he]
    exact W
  have sites := even_changes hK d S he small
  have corr : |tagCorrelation ℓ F| < r - 4 := by
    rw [← amplitude_zero hK hn' d F g e, abs_lt]
    constructor <;> nlinarith [abs_le.mp entry]
  obtain ⟨a,ha,h₁,h₂⟩ := choose_tag _ he' F corr
  obtain ⟨hd,bit,flip⟩ := bit_choice (show Fintype.card Unit ≤ 2 by omega) d
  have hbit : bit = 0 := Subsingleton.elim _ _
  subst bit
  have sel := selected_even hK hn' d F g e 0 hl he' hs' hsq hc entry
  have hA : componentConstant 20 (6*tolerance 4+6) ≤ arrayConstant 20 4 := by
    refine le_trans ?_ (le_max_left _ _)
    unfold componentConstant tolerance
    linarith
  obtain ⟨k,B,hB,hbnd⟩ := CompactSelection.select_family hK hn' d hd F g e 0 he' ha
    evenMap evenInput evenOutput even_add hn hs' hsq hc h₁ sel (fun C _ h =>
      components_even hK hn' d F g e 0 C hl he' hs' hsq hc sites entry (hA.trans h))
  have ord := family_order hK hn' d hd F g e 0 he' ha h₁ h₂ flip k B
  exact ⟨transposeMap (traceDual hK hn') B,a,ha,k,⟨B,hB,rfl⟩,h₁,h₂,
    concrete_even hK d F g ℓ e 0 s _ hs' hsq hl he' ord rfl hbnd⟩

/-- A switch meeting the correlation target gives the six-step fast mixing bound. -/
theorem even_of_switch (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r)
    (bound : let B := jointConstant 2 Unit 20 4
             threshold 2 1 (Update.constant B) (16*B) < s)
    (S : Equiv.Perm K) (he : e ≠ 0) (ht : Gold.tr n e = 1)
    (small : (#{z | S z ≠ z} : ℝ) ≤ 10*s)
    (W : |(∑ z, conjSign hK e S z * conjSign hK e S z⁻¹) - s| ≤ 4) :
    EvenMixesWith hK (by omega) (conjTag S he) ht 20 := by
  obtain ⟨A,a,ha,k,hA,h₁,h₂,track⟩ := even_tracks_switch hK hn hs hsq S he ht small W
  obtain ⟨hc,hd⟩ := joint_large 2 Unit 20 4 (by norm_num)
  have hp : 0 < s := by linarith
  obtain ⟨radius,dist⟩ := fast_bounds _ even_cancel track hc hd (by positivity) hp bound
  refine ⟨A,a,ha,k,hA,h₁,h₂,?_⟩
  rw [fastMixing_hybrid]
  exact fast_profile (m := 2) (l := 1) _ hc hp hsq
    (fun _ => repeated_factor _ _ _ ha _ _) radius dist

end KeyAlternating.CompactOdd
