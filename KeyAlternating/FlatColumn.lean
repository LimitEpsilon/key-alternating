import KeyAlternating.MeanHalf
import KeyAlternating.Criteria

/-!
# The column input from a constant array

The input is a sum of the constant and the selected character, with two entries removed.
The coefficient of the character vanishes in even dimension.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I)
local notation "r" => (Fintype.card K : ℝ)

/-- The two omitted masks are 0 and `e`. -/
noncomputable def truncated (a b : ℝ) (i : K) :=
  if i = 0 ∨ i = e then 0 else a + b * bitSign ℓ i

lemma flat_column (he : ℓ e = 1) (b c : I) :
    ∃ a u : ℝ, |a| ≤ 1 ∧ |u| ≤ 1 ∧ (bit = 0 → u = 0) ∧
      columnData ℓ e bit (flat c) b = truncated ℓ e a u := by
  let p : ℝ := if b = c then 1 else 0
  let q : ℝ := if b+bit = c then 1 else 0
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  refine ⟨(p+q)/2, (p-q)/2, ?_, ?_, ?_, ?_⟩
  · unfold p q; split_ifs <;> norm_num
  · unfold p q; split_ifs <;> norm_num
  · intro ht; simp [p,q,ht]
  funext i
  by_cases hi : i = 0
  · simp [columnData, truncated, dropBit, hi]
  by_cases he' : i = e
  · simp [columnData, truncated, dropBit, he', he, two_add_self]
  have h₀ : i+e ≠ 0 := by rw [← two_sub_eq_add, sub_ne_zero]; exact he'
  rcases (show ℓ i = 0 ∨ ℓ i = 1 from or_iff_not_imp_left.mpr ZMod2_eq_one_of_ne_zero)
    with h|h
  · have ht : (p+q)/2 + (p-q)/2 = p := by ring
    rw [truncated, ite_eq_right (by simp [hi,he']), bitSign, ite_eq_left h, mul_one, ht]
    by_cases hb : b = c <;> simp [p,hb,columnData,dropBit,flat,insertWord,h,hi]
  · have ht : (p+q)/2 + (p-q)/2 * (-1) = q := by ring
    rw [truncated, ite_eq_right (by simp [hi,he']), bitSign,
      ite_eq_right (by simp [h]), ht]
    by_cases hb : b+bit = c <;> simp [q,hb,columnData,dropBit,flat,insertWord,h,h₀]

lemma truncated_sum (he : ℓ e = 1) (a u : ℝ) :
    ∑ j, truncated ℓ e a u j = (r-2)*a := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have h (j : K) : truncated ℓ e a u j = a + u*bitSign ℓ j -
      (if j = 0 then a+u else 0) - (if j = e then a-u else 0) := by
    by_cases hj : j = 0
    · simp [truncated,hj,bitSign,Ne.symm he0]
    by_cases hj' : j = e
    · simp [truncated,hj',bitSign,he,he0]
    simp [truncated,hj,hj']
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,bitSign_sum ℓ e he,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  ring

include hn in
/-- A row sum against a truncated input uses only the two columns and the restricted row sum. -/
lemma truncated_row (he : ℓ e = 1) (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ))
    (a u : ℝ) (b : I) (i : K) :
    residual hK d F g b (truncated ℓ e a u) i =
      a * (2/r - tagKernel d hK F g b i 0 - tagKernel d hK F g b i e) +
        u * restrictedRow d hK F g b e i +
        (if b = 0 ∧ i = 0 then (r-2)*a/r else 0) := by
  have hr : 0 < r := by positivity
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  let U := tagKernel d hK F g b i
  have eq (j : K) : U j * truncated ℓ e a u j =
      a*U j - (if j = 0 then a*U j else 0) - (if j = e then a*U j else 0) +
      u * (U j * (if j = 0 ∨ j = e then 0 else (Even.psi hK (e*j) : ℝ))) := by
    by_cases hj : j = 0
    · simp [truncated,hj,Ne.symm he0]
    by_cases hj' : j = e
    · simp [truncated,hj',he0]
    simp [truncated,hj,hj',ht]
    ring
  unfold U at eq
  simp only [residual, truncated_sum ℓ e he, eq, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_ite_eq',mem_univ,ite_true,tagKernel_row d hK hn,restrictedRow]
  congr 1
  rw [show (r-2)*a/r = a - a*(2/r) by field_simp]
  ring

end KeyAlternating.Fast
