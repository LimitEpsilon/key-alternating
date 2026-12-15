import KeyAlternating.CharacterRows
import KeyAlternating.TagCorrelation
import KeyAlternating.Changes

/-!
# Norm of a centered tag block

The signed difference table acts on the Walsh transform of an input array.
Removing the average and the isolated mask costs at most one extra term in the squared norm.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I) (b : I)
local notation "r" => (Fintype.card K : ℝ)
local notation "E" => (univ.erase (0 : K))

/-- The unnormalized transform of a word array. -/
noncomputable def wordTransform (f : K → ℝ) (i : K) :=
  ∑ j, f j * (Even.psi hK (i*j) : ℝ)

include hn in
lemma word_energy (f : K → ℝ) :
    ∑ i, wordTransform hK f i ^ 2 = r * ∑ i, f i ^ 2 :=
  energy (traceDual hK hn).toEquiv f

lemma word_zero (f : K → ℝ) : wordTransform hK f 0 = ∑ i, f i := by
  simp [wordTransform, Even.psi, chi]

include hn in
lemma word_sum (f : K → ℝ) : ∑ i, wordTransform hK f i = r * f 0 := by
  have h := invert (traceDual hK hn).toEquiv f 0
  simp only [map_zero, show chi 0 = 1 by rfl, Int.cast_one, mul_one] at h
  exact h

/-- The sign selected by the bit mask. -/
noncomputable def channelSign (x : K) : ℝ := chi (d b (g x))

include hn in
lemma transform_column (t j : K) :
    ∑ i, tagKernel d hK F g b i j * Even.psi hK (t*i) =
      (∑ k, signedCount F (channelSign d g b) k t * Even.psi hK (k*j)) / r := by
  rw [tag_col_signed d hK hn F g b t j]
  simp only [signed_transpose F (channelSign d g b)]
  simp only [signedCount, sum_filter, sum_mul, ite_mul,
    zero_mul]
  rw [sum_comm (s := univ) (t := univ)]
  simp only [sum_ite_eq, mem_univ, ite_true]
  apply congrArg (· / r)
  refine sum_congr rfl fun x _ => ?_
  rw [two_sub_eq_add, add_mul, Even.psi_add]
  simp only [tagCharacter, channelSign, Function.comp_apply, Int.cast_mul, mul_comm j]
  ring

/-- The centered action on a channel. The input at mask 0 must vanish in channel 0. -/
noncomputable def residual (f : K → ℝ) (i : K) :=
  (∑ j, tagKernel d hK F g b i j * f j) - (∑ j, f j) / r +
    if b = 0 ∧ i = 0 then (∑ j, f j) / r else 0

include hn in
lemma transform_tag (f : K → ℝ) (t : K) :
    wordTransform hK (fun i => ∑ j, tagKernel d hK F g b i j * f j) t =
      (∑ k, wordTransform hK f k * signedCount F (channelSign d g b) k t) / r := by
  unfold wordTransform
  simp only [sum_mul]
  rw [sum_comm]
  have eq (j : K) : ∑ i, tagKernel d hK F g b i j * f j * (Even.psi hK (t*i) : ℝ) =
      (∑ k, f j * Even.psi hK (k*j) * signedCount F (channelSign d g b) k t) / r := by
    simp only [mul_right_comm _ (f j), ← sum_mul, transform_column hK hn d F g b,
      div_mul_eq_mul_div]
    rw [sum_mul]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  simp only [eq, ← sum_div]
  rw [sum_comm]

include hn in
lemma residual_nonzero (f : K → ℝ) (hf : b = 0 → f 0 = 0) {t : K} (ht : t ≠ 0) :
    wordTransform hK (residual hK d F g b f) t =
      (∑ k ∈ E, wordTransform hK f k *
        (signedCount F (channelSign d g b) k t - if b = 0 then 1 else 0)) / r := by
  have h0 : signedCount F (channelSign d g b) 0 t = 0 := by
    simp [signedCount, Ne.symm ht]
  have ht0 : ∑ j, (Even.psi hK (t*j) : ℝ) = 0 := by
    rw [← Int.cast_sum, Even.sum_psi_mul hK hn, ite_eq_right ht, Int.cast_zero]
  have h := transform_tag hK hn d F g b f t
  unfold wordTransform at h
  have a0 : Even.psi hK 0 = 1 := by simp [Even.psi, chi]
  simp only [wordTransform, residual, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ht0, mul_zero, sub_zero, h]
  rw [← add_sum_erase _ (fun k => (∑ j, f j * (Even.psi hK (k*j) : ℝ)) *
    signedCount F (channelSign d g b) k t) (mem_univ 0), h0, mul_zero, zero_add]
  by_cases hb : b = 0
  · have hs := word_sum hK hn f
    rw [← add_sum_erase _ _ (mem_univ 0), word_zero, hf hb, mul_zero] at hs
    unfold wordTransform at hs
    simp only [hb, true_and, ite_true, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      mul_zero, a0, Int.cast_one, mul_one, mul_sub, sum_sub_distrib]
    rw [sub_div, eq_neg_of_add_eq_zero_left hs, neg_div, sub_eq_add_neg]
  · simp [hb]

include hn in
lemma residual_zero (f : K → ℝ) :
    wordTransform hK (residual hK d F g b f) 0 =
      if b = 0 then wordTransform hK f 0 / r else 0 := by
  have hr : 0 < r := by positivity
  have eq : (∑ i, ∑ j, tagKernel d hK F g b i j * f j) = ∑ j, f j := by
    rw [sum_comm]
    simp only [← sum_mul, tagKernel_col d hK hn, one_mul]
  rw [word_zero, word_zero]
  simp only [residual, sum_add_distrib, sum_sub_distrib, eq, sum_const, card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hr.ne', sub_self, zero_add]
  by_cases hb : b = 0 <;> simp [hb]

include hn in
/-- The squared norm in difference coordinates bounds the squared norm after Walsh conjugation. -/
theorem residual_energy (f : K → ℝ) (hf : b = 0 → f 0 = 0) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ w : K → ℝ, ∑ j ∈ E, (∑ i ∈ E, w i *
        (signedCount F (channelSign d g b) i j - if b = 0 then 1 else 0))^2 ≤
      D * ∑ i ∈ E, w i^2) :
    ∑ i, residual hK d F g b f i ^ 2 ≤ (1+D)/r^2 * ∑ i, f i^2 := by
  let w := wordTransform hK f
  let v := wordTransform hK (residual hK d F g b f)
  have hr : 0 < r := by positivity
  have nz : ∑ t ∈ E, v t ^ 2 ≤ D * (∑ i ∈ E, w i^2) / r^2 := by
    refine Eq.trans_le (sum_congr rfl (fun t ht =>
      congrArg (· ^ 2) (residual_nonzero hK hn d F g b f hf (ne_of_mem_erase ht)))) ?_
    simp only [div_pow, ← sum_div]
    exact div_le_div_of_nonneg_right (h w) (by positivity)
  have z : v 0 ^ 2 ≤ w 0 ^ 2 / r^2 := by
    unfold v w
    rw [residual_zero hK hn]
    split_ifs
    · rw [div_pow]
    · simp; positivity
  have h₁ : w 0 ^ 2 ≤ ∑ i, w i^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)
  have h₂ : ∑ i ∈ E, w i^2 ≤ ∑ i, w i^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hr
  rw [← word_energy hK hn, mul_left_comm r, ← word_energy hK hn f,
    ← add_sum_erase _ _ (mem_univ 0)]
  refine (add_le_add z nz).trans ?_
  rw [← add_div, div_mul_eq_mul_div, add_mul, one_mul]
  exact div_le_div_of_nonneg_right (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hd)) (by positivity)

/-- A scaled inversion permutes the output differences of inversion. -/
noncomputable def scaledInv {a : K} (ha : a ≠ 0) : Equiv.Perm K :=
  (Even.invPerm K).trans (Equiv.mulLeft₀ a ha)

lemma scale_energy {a : K} (ha : a ≠ 0) (σ w : K → ℝ) (c : ℝ) :
    ∑ j ∈ E, (∑ i ∈ E, w i * (signedCount (scaledInv ha) σ i j - c))^2 =
    ∑ j ∈ E, (∑ i ∈ E, w i * (signedCount (Even.invPerm K) σ i j - c))^2 := by
  symm
  refine sum_equiv (Equiv.mulLeft₀ a ha) (by simp [ha]) ?_
  intro j _
  have eq (i : K) : signedCount (scaledInv ha) σ i (a*j) =
      signedCount (Even.invPerm K) σ i j := by
    simp only [signedCount, scaledInv, Equiv.trans_apply, Equiv.mulLeft₀_apply,
      ← mul_sub, mul_right_inj' ha]
  simp only [Equiv.mulLeft₀_apply, eq]

include hn in
/-- The norm bound for a tag block after changing the permutation and signs at sites in `S`. -/
theorem tag_norm (S : Finset K) {a γ : K} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (same : ∀ x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x = cubic hK γ x))
    (f : K → ℝ) (hf : b = 0 → f 0 = 0) :
    ∑ i, residual hK d F g b f i ^ 2 ≤
      (1+(2*(30*r) + 32*(#S : ℝ)^2))/r^2 * ∑ i, f i^2 := by
  refine residual_energy hK hn d F g b f hf (by positivity) ?_
  intro w
  have ht (x : K) : |channelSign d g b x| = 1 := by
    unfold channelSign chi
    split_ifs <;> norm_num
  by_cases hb : b = 0
  · rw [ite_eq_left hb]
    refine change_energy F (scaledInv ha) _ (fun _ => 1) S ht (by simp) ?_ _ _
      ((scale_energy ha _ w _).trans_le (unsigned_energy hK hn w))
    intro x hx
    exact ⟨(same x hx).1, by simp [hb, channelSign, chi]⟩
  rw [ite_eq_right hb]
  refine change_energy F (scaledInv ha) _ (cubic hK γ) S ht ?_ ?_ _ _ ?_
  · intro x
    unfold cubic Even.psi chi
    split_ifs <;> norm_num
  · exact fun x hx => ⟨(same x hx).1, (same x hx).2 hb⟩
  · rw [scale_energy]
    simpa only [sub_zero] using signed_energy hK hn hγ w

end KeyAlternating.Fast
