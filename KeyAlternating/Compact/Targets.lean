import KeyAlternating.Compact.Channels
import KeyAlternating.Compact.OddRegroup
import KeyAlternating.Compact.OddTransferTargets

/-!
# Channel estimates after switching

The switched coordinates carry the eight normalized sums to the required
bit channel. Outside the switched sites, their inverse images under inversion
and the flipped sites, the original tag and cubic formulas still hold.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I]
    (d : I ≃+ Dual (ZMod 2) I) (g : K → I) (bit : I) (S : Equiv.Perm K)
    {e γ : K} {s : ℝ} {V : K → ℝ}

local notation "X" => (conjSign hK e S)

private lemma conjugate_opposite (he : e ≠ 0) (ht : Gold.tr n e = 1)
    (shift : ∀ z, S (z+1) = S z + 1)
    (shared : ∀ z, z+1 = partner K z → V z = X z)
    (realize : ∀ z, channelSign d g bit (conjInput S he z) = V z)
    (x : K) (gap : conjTag S he x + conjTag S he (x+e) = e) :
    d bit (g x + g (x+e)) = 1 := by
  obtain ⟨z,rfl⟩ := (conjInput S he).surjective x
  have hz := (conj_gap_iff S he shift z).mp gap
  have hw : z+1+1 = partner K (z+1) := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, hz, partner_apply, partner_apply, inv_inv,
      add_assoc, CharTwo.add_self_eq_zero, add_zero, inv_inv]
  rw [← conjInput_shift S he shift]
  apply ZMod2_eq_one_of_ne_zero
  intro h₀
  have h : (chi (d bit (g (conjInput S he z) + g (conjInput S he (z+1)))) : ℝ) = -1 := by
    rw [map_add, chi_add, Int.cast_mul]
    change channelSign d g bit _ * channelSign d g bit _ = -1
    rw [realize, realize, shared z hz, shared _ hw, conjSign_shift S hK ht shift,
      mul_neg, ← sq, ← sq_abs, conjSign_abs]
    norm_num
  norm_num [h₀, chi] at h

include hn in
/-- The diagonal correlation and the eight bit sums give all eleven channel targets. -/
theorem conjugate_targets (he : e ≠ 0) (ht : Gold.tr n e = 1) (h₀ : S 0 = 0)
    (shift : ∀ z, S (z+1) = S z + 1)
    (W : |(∑ z, X z * X z⁻¹) - s| ≤ 4) (sums : GoodSums X V s)
    (shared : ∀ z, z+1 = partner K z → V z = X z)
    (realize : ∀ z, channelSign d g bit (conjInput S he z) = V z) :
    Targets hK d (conjTag S he) g e bit s 32 := by
  have zero (z : K) : phase hK 0 id z = 1 := by simp [phase, Even.psi, chi]
  have at_e (z : K) : phase hK (e*e) id (S z) = X z := by rw [← sq]; rfl
  refine ⟨conj_gaps hK S hn he shift, conjugate_opposite hK d g bit S he ht shift shared realize,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conj_amplitude_zero hK d g S he]
    exact W.trans (by norm_num)
  · intro i hi j hj
    rw [conj_amplitude hK d g S he]
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · simpa only [realize, zero_mul, zero, one_mul, mul_one] using sums.plain
    · simpa only [realize, zero_mul, mul_zero, zero, one_mul, mul_one, at_e, mul_comm]
        using sums.left
    · simpa only [realize, zero_mul, mul_zero, zero, one_mul, mul_one, at_e, mul_comm]
        using sums.right
    · simpa only [realize, at_e, mul_comm, mul_left_comm, mul_assoc] using sums.both
  · rw [conj_forward hK d g S he ht h₀ shift, abs_le]
    constructor <;> linarith only [abs_le.mp W]
  · intro i hi
    rw [conj_row hK d g S he shift]
    rcases hi with rfl | rfl
    · simpa only [realize, zero_mul, zero, mul_one] using sums.out
    · simpa only [realize, at_e, mul_comm, mul_left_comm, mul_assoc] using sums.out_signed
  · rw [conj_backward hK d g S he ht h₀ shift, abs_le]
    constructor <;> linarith only [abs_le.mp W]
  · rw [conj_col hK d g S he shift]
    simpa only [realize, zero_mul, zero, mul_one] using sums.back
  · rw [conj_col hK d g S he shift]
    simpa only [realize, at_e, mul_comm, mul_left_comm, mul_assoc] using sums.back_signed

variable [Fintype I] [DecidableEq I]

omit [Module (ZMod 2) K] in
/-- A switch can affect the tag at either end of an inversion pair.
A corrected bit can affect only its own site. -/
theorem conjugate_changes (he : e ≠ 0) (hl : Fintype.card I = 2) (hbit : bit ≠ 0)
    (hγ : γ ≠ 0) (smallE : (#{z | S z ≠ z} : ℝ) ≤ 10*s)
    (T : Finset K) (smallT : (#T : ℝ) ≤ 2000000*s)
    (same : ∀ z, z ∉ T → V z = X z * cubic hK γ z)
    (realize : ∀ z, channelSign d g bit (conjInput S he z) = V z) :
    Changes hK d (conjTag S he) g s 2000020 := by
  obtain ⟨U,bound,off⟩ := conj_support S he smallE
  have small : (#(T ∪ U) : ℝ) ≤ 2000020*s := by
    have count : (#(T ∪ U) : ℝ) ≤ (#T : ℝ) + #U := by exact_mod_cast card_union_le T U
    linarith only [count, bound, smallT]
  refine ⟨(T ∪ U).map (conjInput S he).toEmbedding, e^2, γ/e^3, e, pow_ne_zero _ he,
    div_ne_zero hγ (pow_ne_zero _ he), by simpa using small, ?_⟩
  intro b x hx
  obtain ⟨z,rfl⟩ := (conjInput S he).surjective x
  have hz : z ∉ T ∪ U := fun h => hx (mem_map_of_mem (conjInput S he).toEmbedding h)
  have hT : z ∉ T := fun h => hz (mem_union_left _ h)
  obtain ⟨fixed,tag⟩ := off z (fun h => hz (mem_union_right _ h))
  refine ⟨tag, ?_⟩
  intro hb
  have un : ({bit,0} : Finset I) = univ := eq_univ_of_card _ (by simp [hl,hbit])
  have hmem : b ∈ ({bit,0} : Finset I) := un ▸ mem_univ b
  have h : b = bit := by simpa [hb] using hmem
  subst b
  rw [realize, same z hT, conjInput_apply, fixed]
  have eq : γ/e^3 * (e*z)^3 = γ*z^3 := by field_simp
  simp only [conjSign, fixed, phase, id_eq, cubic, eq, sq, mul_assoc]

end KeyAlternating.CompactOdd
