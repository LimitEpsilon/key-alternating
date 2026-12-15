import KeyAlternating.Channels

/-!
# The signed sums of the tag kernel

The signed row and column sums are autocorrelations of signs on the field.
The sum with both signs counts pairs with a prescribed difference before and after the permutation.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (F : Equiv.Perm K) (g : K → I) (b : I)
local notation "r" => (Fintype.card K : ℝ)

/-- The transpose uses the inverse permutation with the signs in the inverse order. -/
lemma tag_transpose (i j : K) :
    tagKernel d hK F g b i j = tagKernel d hK F.symm (g ∘ F.symm) b j i := by
  rw [tagKernel, tagKernel, ← Equiv.sum_comp F
    (fun v => (chi (d b ((g ∘ F.symm) v)) : ℝ) * Even.psi hK (j * F.symm v + i*v))]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, add_comm (j*_ : K)]

include hn in
theorem tagKernel_col (j : K) : ∑ i, tagKernel d hK F g b i j = 1 := by
  simp only [tag_transpose d hK F g b]
  exact tagKernel_row d hK hn F.symm (g ∘ F.symm) b j

include hn in
/-- The channel at bit mask 0 has an isolated entry at the origin. -/
lemma tag_origin (j : K) : tagKernel d hK F g 0 0 j = if j = 0 then 1 else 0 := by
  have hr : 0 < r := by positivity
  simp only [tagKernel, map_zero, LinearMap.zero_apply, show chi 0 = 1 by rfl,
    Int.cast_one, one_mul, zero_mul, zero_add, ← Int.cast_sum, Even.sum_psi_mul hK hn]
  split_ifs <;> simp [hr.ne']

/-- A tag sign at a fixed output mask. -/
noncomputable def tagCharacter (i x : K) : ℝ := chi (d b (g x)) * (Even.psi hK (i * F x) : ℝ)

include hn in
/-- The autocorrelation gives the signed row sum, including the zero mask. -/
theorem tag_row_signed (e i : K) :
    ∑ j, tagKernel d hK F g b i j * Even.psi hK (e*j) =
      (∑ x, tagCharacter d hK F g b i x * tagCharacter d hK F g b i (x+e)) / r := by
  have hr : 0 < r := by positivity
  have h := autocorrelation hK hn e (tagCharacter d hK F g b i)
  have hentry (j : K) : tagKernel d hK F g b i j =
      (∑ x, tagCharacter d hK F g b i x * Even.psi hK (x*j))^2 / r^2 := by
    simp only [tagKernel, div_pow, tagCharacter, Even.psi_add, Int.cast_mul, ← mul_assoc,
      mul_comm j]
  simp only [hentry, div_mul_eq_mul_div, ← sum_div]
  rw [h]
  field_simp

include hn in
/-- The signed column sum uses the inverse tag permutation. -/
theorem tag_col_signed (e j : K) :
    ∑ i, tagKernel d hK F g b i j * Even.psi hK (e*i) =
      (∑ x, tagCharacter d hK F.symm (g ∘ F.symm) b j x *
        tagCharacter d hK F.symm (g ∘ F.symm) b j (x+e)) / r := by
  simp only [tag_transpose d hK F g b]
  exact tag_row_signed d hK hn F.symm (g ∘ F.symm) b e j

include hn in
/-- A forbidden difference makes the sum with both signs vanish before deletion of the zero mask. -/
theorem tag_gap (e : K) (gap : ∀ x, F x + F (x+e) ≠ e) :
    ∑ i, (∑ j, tagKernel d hK F g b i j * Even.psi hK (e*j)) *
      Even.psi hK (e*i) = 0 := by
  simp only [tag_row_signed d hK hn F g b, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  suffices h : ∀ x, ∑ i, tagCharacter d hK F g b i x *
      tagCharacter d hK F g b i (x+e) * Even.psi hK (e*i) = 0 by simp [h]
  intro x
  have eq (i : K) : tagCharacter d hK F g b i x * tagCharacter d hK F g b i (x+e) *
      Even.psi hK (e*i) =
      (chi (d b (g x)) : ℝ) * chi (d b (g (x+e))) * Even.psi hK ((F x + F (x+e) + e)*i) := by
    simp only [tagCharacter, add_mul, Even.psi_add, Int.cast_mul, mul_comm i]
    ring
  simp only [eq, ← mul_sum, ← Int.cast_sum, Even.sum_psi_mul hK hn,
    Even.add_eq_zero_iff_eq', gap x, ite_false, Int.cast_zero, mul_zero]

include hn in
/-- Deleting the isolated mask subtracts 1 in the constant channel. -/
theorem tag_gap_erase (e : K) (gap : ∀ x, F x + F (x+e) ≠ e) :
    ∑ i ∈ univ.erase 0, (∑ j ∈ univ.erase 0, tagKernel d hK F g 0 i j *
      Even.psi hK (e*j)) * Even.psi hK (e*i) = -1 := by
  have h := tag_gap d hK hn F g 0 e gap
  have h0 : Even.psi hK 0 = 1 := by simp [Even.psi, chi]
  have hcol (i : K) : tagKernel d hK F g 0 i 0 = if i = 0 then 1 else 0 := by
    rw [tag_transpose, tag_origin d hK hn]
  rw [← add_sum_erase _ _ (mem_univ 0)] at h
  have hs (i : K) (hi : i ∈ univ.erase (0 : K)) :
      ∑ j, tagKernel d hK F g 0 i j * Even.psi hK (e*j) =
        ∑ j ∈ univ.erase 0, tagKernel d hK F g 0 i j * Even.psi hK (e*j) := by
    rw [sum_erase_eq_sub (mem_univ _), hcol, ite_eq_right (ne_of_mem_erase hi), zero_mul, sub_zero]
  rw [sum_congr rfl (fun i hi => congrArg (· * (Even.psi hK (e*i) : ℝ)) (hs i hi))] at h
  simp only [tag_origin d hK hn, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true,
    mul_zero, h0, Int.cast_one, mul_one] at h
  linarith

end KeyAlternating.Fast
