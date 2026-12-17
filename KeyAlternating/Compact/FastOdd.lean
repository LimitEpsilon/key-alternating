import KeyAlternating.Compact.OddBitRule
import KeyAlternating.Compact.Targets
import KeyAlternating.Compact.OddTransfer

/-!
# The compact odd-width construction with unchanged inversion

One value of the ordinary binary Kloosterman sum suffices. For each
fixed ordering of the words the bit rule uses eight signed cutoffs.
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

/-- The full conclusion for the given tag, bit and linear exchange. -/
def MixesWith (F : Equiv.Perm K) (g : K → I) (e : K)
    (he : traceDual hK hn e e = 1) (L : ℝ) : Prop :=
  let B := jointConstant 6 I L 32
  let C := uniformConstant 5 (Update.constant B) (16*B)
  let ℓ := traceDual hK hn e
  ∃ (A : K ≃+ K) (a : K) (ha : a ≠ 0) (k : K),
    CompactSelection.CompactAdjoint hK hn A ∧ ℓ a = 0 ∧ ℓ (F 0 + F a) = 0 ∧
    FastMixing (hybrid F g A ha (A k) (oddOrder hK hn d e bit he)) r 2 9 C

lemma trace_one {e : K} (ht : Gold.tr n e = 1) : traceDual hK hn e e = 1 := by
  simp [traceDual_apply, Gold.trForm, ← sq, Gold.tr_sq hK, ht]

theorem at_switch (hn' : 2 ≤ n) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hs : 10^9 ≤ s) (hsq : s^2 = r)
    (bound : let B := jointConstant 6 I 2000020 32
             threshold 5 2 (Update.constant B) (16*B) < s)
    {e : K} (he : e ≠ 0) (ht : Gold.tr n e = 1) (S : Equiv.Perm K)
    (shift : ∀ z, S (z+1) = S z + 1) (zero : S 0 = 0)
    (few : (#{z | S z ≠ z} : ℝ) ≤ s)
    (W : |(∑ z, conjSign hK e S z * conjSign hK e S z⁻¹) - s| ≤ 4) :
    ∃ (γ : K) (c : Cuts K), γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      MixesWith hK hn d bit (conjTag S he)
        (bitRule hK rank (conjSign hK e S) bit (conjInput S he) γ c)
        e (trace_one hK hn ht) 2000020 := by
  let X := conjSign hK e S
  have hx : Sign X := conjSign_abs S hK e
  have h₀ : X 0 = 1 := by simp [X,conjSign,zero,phase,Even.psi,chi]
  have hX : ∑ z, X z = 0 := by
    refine (Equiv.sum_comp S (phase hK (e^2) id)).trans ?_
    simp [phase,← Int.cast_sum,Even.sum_psi_mul hK hn,he]
  obtain ⟨γ,c,hγ,htr,sums,shared,T,small,same⟩ :=
    choose_rule hK hn rank X hx h₀ hX (conjSign_shift S hK ht shift) hs hsq W
  let N := conjInput S he
  let g := bitRule hK rank X bit N γ c
  have realize : ∀ z, channelSign d g bit (N z) = bitSignAt hK rank X γ c z :=
    bit_realized hK rank X d bit N hl hbit hx γ c
  have targets := conjugate_targets hK hn d g bit S he ht zero shift W sums shared realize
  have smallE : (#{z | S z ≠ z} : ℝ) ≤ 10*s := by linarith only [few,hs]
  have changes := conjugate_changes hK d g bit S he hl hbit hγ smallE T small same realize
  refine ⟨γ,c,hγ,htr,?_⟩
  have hs' : 1 ≤ s := by linarith only [hs]
  have large : s + 32 < r - 4 := by nlinarith only [hs,hsq]
  exact fast_of_targets hK hn d (conjTag S he) g e bit (L := 2000020) (D := 32)
    (trace_one hK hn ht) hl hbit hn' hs' hsq (by norm_num) large changes targets bound

theorem odd_of_kloosterman (hn' : 3 ≤ n) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hs : 10^9 ≤ s) (hsq : s^2 = r)
    (bound : let B := jointConstant 6 I 2000020 32
             threshold 5 2 (Update.constant B) (16*B) < s)
    (value : OddValue hK s) :
    ∃ (e γ : K) (he : e ≠ 0) (ht : Gold.tr n e = 1) (c : Cuts K),
      γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      MixesWith hK hn d bit (scaledInv (pow_ne_zero 2 he))
        (bitRule hK rank (phase hK (e^2) id) bit (Equiv.mulLeft₀ e he) γ c)
        e (trace_one hK hn ht) 2000020 := by
  obtain ⟨e,ht,W⟩ := choose_scale hK hn' value
  have he : e ≠ 0 := by intro h; simp [h,Gold.tr_zero] at ht
  let S := Equiv.refl K
  have small : (#{z | S z ≠ z} : ℝ) ≤ s := by simp [S]; linarith
  obtain ⟨γ,c,hγ,htr,mix⟩ := at_switch hK hn rank d bit (by omega) hl hbit hs hsq bound
    he ht S (fun _ => rfl) rfl small W
  have eq : conjTag S he = scaledInv (pow_ne_zero 2 he) := conjTag_refl he
  rw [eq] at mix
  exact ⟨e,γ,he,ht,c,hγ,htr,mix⟩

end KeyAlternating.CompactOdd
