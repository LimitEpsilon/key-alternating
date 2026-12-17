import KeyAlternating.Compact.OddProfiles
import KeyAlternating.Compact.OddCorrection
import KeyAlternating.Compact.SharedGaps
import KeyAlternating.Compact.OddTransferTargets

/-!
# The bit rule in normalized tag coordinates

An arbitrary fixed order of the words gives eight cutoffs. Evaluating the
bit uses the given word sign, a cubic phase and the corresponding cutoff.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (rank : K ≃ Fin (Fintype.card K)) (X : K → ℝ)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (bit : I) {s : ℝ}

noncomputable def bitSignAt (γ : K) (c : Cuts K) : K → ℝ :=
  corrected rank X (fun z => X z * cubic hK γ z) c

/-- Apply the local tests after returning to normalized tag coordinates. -/
noncomputable def bitRule (N : Equiv.Perm K) (γ : K) (c : Cuts K) (v : K) : I :=
  if bitSignAt hK rank X γ c (N.symm v) = 1 then 0 else bit

lemma bit_realized (N : Equiv.Perm K) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hx : Sign X) (γ : K) (c : Cuts K) (z : K) :
    channelSign d (bitRule hK rank X bit N γ c) bit (N z) = bitSignAt hK rank X γ c z := by
  have ne : d bit bit ≠ 0 := by
    intro h
    apply hbit
    apply d.injective
    rw [map_zero]
    ext i
    have un : ({bit,0} : Finset I) = univ := eq_univ_of_card _ (by simp [hl,hbit])
    have hi : i ∈ ({bit,0} : Finset I) := un ▸ mem_univ i
    rcases (show i = bit ∨ i = 0 by simpa using hi) with rfl|rfl <;> simp [h]
  have ht : Sign (fun z => X z * cubic hK γ z) := by
    intro x
    change |X x * phase hK γ (fun y => y^3) x| = 1
    rw [abs_mul, hx, phase_abs, one_mul]
  have hu : Sign (bitSignAt hK rank X γ c) := corrected_sign ht
  obtain ⟨b,hb⟩ := pm_cases (hu z)
  simp only [channelSign,bitRule,Equiv.symm_apply_apply,← hb]
  cases b <;> norm_num [pm,chi,ne]

include hn in
/-- The same coefficient and cutoffs give all target sums, a small exceptional
set, and opposite bits at the shared gaps. -/
theorem choose_rule (hx : Sign X) (h₀ : X 0 = 1) (hX : ∑ x, X x = 0)
    (shift : ∀ x, X (x+1) = -X x) (hs : 10^9 ≤ s) (hsq : s^2 = Fintype.card K)
    (W : |(∑ z, X z * X z⁻¹) - s| ≤ 4) :
    ∃ (γ : K) (c : Cuts K), γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      GoodSums X (bitSignAt hK rank X γ c) s ∧
      (∀ z, z+1 = partner K z → bitSignAt hK rank X γ c z = X z) ∧
      ∃ S : Finset K, (#S : ℝ) ≤ 2000000*s ∧
        ∀ z ∉ S, bitSignAt hK rank X γ c z = X z * cubic hK γ z := by
  obtain ⟨γ,hγ,htr,hp⟩ :=
    choose_profiles_of_sign hK hn X hx h₀ hX shift (by linarith) hsq W
  let T := fun z => X z * cubic hK γ z
  have ht : Sign T := by
    intro z
    change |X z * phase hK γ (fun y => y^3) z| = 1
    rw [abs_mul, hx, phase_abs, one_mul]
  have share : ∀ z, z+1 = partner K z → T z = X z := by
    intro z h
    rcases shared_cube h.symm with rfl|hz
    · simp [T,cubic,Even.psi,chi]
    · simp [T,cubic,hz,Even.psi_eq,htr]
  obtain ⟨c,good,small⟩ := correct_profiles rank hp hx ht shift share hs hsq
  refine ⟨γ,c,hγ,htr,good,?_,sites rank X T c,small,?_⟩
  · intro z hz
    have hz' := shared_untouched (rank := rank) (c := c) shift share hz
    change corrected rank X T c z = _
    rw [corrected,ite_eq_right hz',share z hz]
  · intro z hz
    change corrected rank X T c z = T z
    rw [corrected,ite_eq_right hz]

end KeyAlternating.CompactOdd
