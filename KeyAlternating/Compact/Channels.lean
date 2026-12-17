import KeyAlternating.Compact.Tag

/-!
# Channel sums in switched coordinates

The linear character is evaluated at the switched word. The forward and
reverse partners on the normalized words are still translation by one and
its conjugate by inversion.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

/-- Away from a switched word or its inverse, the tag is still scaled inversion.
This exceptional set works for both parities. -/
theorem conj_support {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Equiv.Perm K) {e : K} (he : e ≠ 0) {s : ℝ} (small : (#{z | S z ≠ z} : ℝ) ≤ 10*s) :
    ∃ U : Finset K, (#U : ℝ) ≤ 20*s ∧ ∀ z ∉ U, S z = z ∧
      conjTag S he (conjInput S he z) = e^2 * (conjInput S he z)⁻¹ := by
  let E := univ.filter fun z => S z ≠ z
  let J := (Equiv.inv K).toEmbedding
  let U := E ∪ E.map J
  have bound : (#U : ℝ) ≤ 20*s := by
    have count : #U ≤ #E + #E := (card_union_le _ _).trans (by rw [card_map])
    have le : (#U : ℝ) ≤ (#E : ℝ) + #E := by exact_mod_cast count
    change (#E : ℝ) ≤ 10*s at small
    linarith only [le, small]
  refine ⟨U,bound,fun z hz => ?_⟩
  have fixed : S z = z := by
    by_contra h
    exact hz (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have fixed' : S z⁻¹ = z⁻¹ := by
    by_contra h
    have mem : z⁻¹ ∈ E := mem_filter.mpr ⟨mem_univ _,h⟩
    exact hz (mem_union_right _ (mem_map.mpr ⟨_,mem,inv_inv z⟩))
  refine ⟨fixed, ?_⟩
  rw [conjTag_apply, conjInput_apply, conjInput_apply, fixed, fixed']
  exact (scaled_apply he z).symm

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) {e : K}
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I]
    (d : I ≃+ Dual (ZMod 2) I) (g : K → I) (S : Equiv.Perm K)

local notation "X" => (conjSign hK e S)

include hK in
/-- The change of coordinates preserves the number of shared gaps. -/
theorem conj_gaps (hn : n ≠ 0) (he : e ≠ 0) (shift : ∀ z, S (z+1) = S z + 1) :
    #{x | conjTag S he x + conjTag S he (x+e) = e} ≤ 4 := by
  let A := (conjInput S he).symm.trans (Equiv.mulLeft₀ e he)
  refine le_trans (card_le_card_of_injOn A ?_ A.injective.injOn) (scaled_gaps hK hn he)
  intro x hx
  obtain ⟨z,rfl⟩ := (conjInput S he).surjective x
  have hz := (conj_gap_iff S he shift z).mp (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [A, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.mulLeft₀_apply]
  exact (scaled_gap_iff he z).mpr hz.symm

/-- Reindex the Walsh amplitude by the normalized input. -/
theorem conj_amplitude (he : e ≠ 0) (b : I) (i j : K) :
    tagAmplitude hK d (conjTag S he) g b i j =
      ∑ z, channelSign d g b (conjInput S he z) *
        (phase hK (i*e) id (S z⁻¹) * phase hK (j*e) id (S z)) := by
  unfold tagAmplitude
  rw [← Equiv.sum_comp (conjInput S he)]
  simp only [conjTag_apply]
  simp only [conjInput_apply, Even.psi_add, Int.cast_mul, channelSign, phase, id_eq, mul_assoc]

omit [Module (ZMod 2) K] in
/-- Forward correlations pair `z` with `z+1`. -/
theorem conj_row (he : e ≠ 0) (shift : ∀ z, S (z+1) = S z + 1) (b : I) (i : K) :
    forward d hK (conjTag S he) g b e i =
      ∑ z, (channelSign d g b (conjInput S he z) * phase hK (i*e) id (S z⁻¹)) *
        (channelSign d g b (conjInput S he (z+1)) * phase hK (i*e) id (S (z+1)⁻¹)) := by
  unfold forward
  rw [← Equiv.sum_comp (conjInput S he)]
  simp only [tagCharacter, ← conjInput_shift S he shift, conjTag_apply]
  simp only [conjInput_apply, channelSign, phase, id_eq, mul_assoc]

omit [Module (ZMod 2) K] in
/-- Reverse correlations pair `z` with the inverse of `z⁻¹+1`. -/
theorem conj_col (he : e ≠ 0) (shift : ∀ z, S (z+1) = S z + 1) (b : I) (j : K) :
    backward d hK (conjTag S he) g b e j =
      ∑ z, (channelSign d g b (conjInput S he z) * phase hK (j*e) id (S z)) *
        (channelSign d g b (conjInput S he (partner K z)) *
          phase hK (j*e) id (S (partner K z))) := by
  rw [backward, conjTag_symm, conj_row hK d _ S he shift]
  symm
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun z => ?_
  simp only [channelSign, Function.comp_apply, Equiv.inv_apply, conjTag_apply, inv_inv,
    partner_apply]

/-- The zero channel at the selected masks is a single inversion correlation. -/
theorem conj_amplitude_zero (he : e ≠ 0) :
    tagAmplitude hK d (conjTag S he) g 0 e e = ∑ z, X z * X z⁻¹ := by
  rw [conj_amplitude hK d g S he]
  simp only [channelSign, map_zero, LinearMap.zero_apply, show chi 0 = 1 by rfl,
    Int.cast_one, one_mul, ← sq e, conjSign]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The forward correction is independent of how the words were switched. -/
theorem conj_forward (he : e ≠ 0) (ht : Gold.tr n e = 1) (h₀ : S 0 = 0)
    (shift : ∀ z, S (z+1) = S z + 1) :
    forward d hK (conjTag S he) g 0 e e = (∑ z, X z * X z⁻¹) - 4 := by
  rw [conj_row hK d g S he shift]
  simp only [channelSign, map_zero, LinearMap.zero_apply, show chi 0 = 1 by rfl, Int.cast_one,
    one_mul, ← sq e]
  exact correlation X (conjSign_shift S hK ht shift) (by simp [conjSign, phase, h₀, Even.psi, chi])

/-- Conjugated inversion is its own inverse. -/
theorem conj_backward (he : e ≠ 0) (ht : Gold.tr n e = 1) (h₀ : S 0 = 0)
    (shift : ∀ z, S (z+1) = S z + 1) :
    backward d hK (conjTag S he) g 0 e e = (∑ z, X z * X z⁻¹) - 4 := by
  rw [backward, conjTag_symm, conj_forward hK d _ S he ht h₀ shift]

end KeyAlternating.CompactOdd
