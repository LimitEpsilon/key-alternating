import KeyAlternating.Parity
import KeyAlternating.Coefficients

/-!
# Expansion of the leading coordinates

The selected entries use two columns and one restricted row sum.
The signed difference also uses the reverse correlations at the two selected masks.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) {s : ℝ}
    (z : Input I) (y : TestIndex I → ℝ)
local notation "r" => (Fintype.card K : ℝ)

/-- The two half means in the first row. -/
def baseMean (z : Input I) (y : TestIndex I → ℝ) :=
  z.p + y (.inl (false,false,0)) + y (.inl (true,false,0))

lemma bitSign_sum (he : ℓ e = 1) : ∑ i, bitSign ℓ i = 0 := by
  have hv : ℓ ≠ 0 := by intro h; simp [h] at he
  have h (i : K) : bitSign ℓ i = (chi (ℓ i) : ℝ) := by
    unfold bitSign chi
    split_ifs <;> norm_num
  simp only [h, ← Int.cast_sum, sum_chi, ite_eq_right hv, Int.cast_zero]

lemma bitSign_trace (i : K) :
    bitSign (traceDual hK hn e) i = (Even.psi hK (e*i) : ℝ) := by
  rw [bitSign, traceDual_apply, Even.psi, chi]
  split_ifs <;> norm_num

lemma peaks_sum (he : ℓ e = 1) (s : ℝ) (b : I) :
    ∑ j, peaks ℓ e s z.M z.H z.T b j = s * (z.H b + z.T b) := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have p (j : K) : peaks ℓ e s z.M z.H z.T b j =
      z.M b * bitSign ℓ j + (if j = 0 then s*z.H b - z.M b else 0) +
        (if j = e then s*z.T b + z.M b else 0) := by
    by_cases hj : j = 0
    · simp [peaks, hj, Ne.symm he0, bitSign]
    by_cases h : j = e
    · simp [peaks, h, he0, bitSign, he]
    simp [peaks, hj, h]
  simp only [p, sum_add_distrib, ← mul_sum, bitSign_sum ℓ e he, sum_ite_eq', mem_univ, ite_true]
  ring

lemma peaks_image (he : ℓ e = 1) (s : ℝ)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (b : I) (i : K) :
    ∑ j, tagKernel d hK F g b i j * peaks ℓ e s z.M z.H z.T b j =
      restrictedRow d hK F g b e i * z.M b + s * tagKernel d hK F g b i 0 * z.H b +
      s * tagKernel d hK F g b i e * z.T b := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have eq (j : K) : (if j = 0 then z.H b else if j = e then z.T b else 0) =
      (if j = 0 then z.H b else 0) + (if j = e then z.T b else 0) := by
    by_cases hj : j = 0 <;> simp [hj, Ne.symm he0]
  simp only [peaks, eq, ht, mul_add, sum_add_distrib]
  rw [← add_assoc]
  congr 2
  · rw [restrictedRow, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]; ring
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]; ring

/-- The mean correction vanishes at the isolated mask in the constant channel. -/
lemma column_expand (he : ℓ e = 1) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (b : I) (i : K) :
    s * columnPart hK d F g ℓ e s z y b i =
      (baseMean z y - (if b = 0 ∧ i = 0 then baseMean z y else 0)) +
      r * tagKernel d hK F g b i 0 * z.H b + r * tagKernel d hK F g b i e * z.T b +
      s * restrictedRow d hK F g b e i * z.M b := by
  simp only [columnPart, mainColumn, WithLp.ofLp_toLp, residual,
    peaks_sum ℓ e z he, peaks_image hK d F g ℓ e z he s ht, Input.first, baseMean]
  rw [← hsq]
  split_ifs <;> field_simp <;> ring

include hn in
/-- The signed sum of the column separates the two reverse correlations and the bit coefficient. -/
lemma signed_expand (he : ℓ e = 1) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (b : I) :
    signedPart ℓ (columnPart hK d F g ℓ e s z y) b =
      -(if b = 0 then baseMean z y else 0) / s +
      backward d hK F g b e 0 / s * z.H b + backward d hK F g b e e / s * z.T b +
      (∑ i, restrictedRow d hK F g b e i * Even.psi hK (e*i)) * z.M b := by
  let χ := bitSign ℓ
  have col (j : K) : ∑ i, tagKernel d hK F g b i j * χ i = backward d hK F g b e j / r := by
    simp only [χ,ht]
    exact tag_col_signed d hK hn F g b e j
  have signed : ∑ i, restrictedRow d hK F g b e i * χ i =
      ∑ i, restrictedRow d hK F g b e i * Even.psi hK (e*i) := by simp only [χ,ht]
  have corr : ∑ i, (if b = 0 ∧ i = 0 then baseMean z y else 0) * χ i =
      if b = 0 then baseMean z y else 0 := by
    by_cases hb : b = 0
    · simp only [hb, true_and, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      simp [χ,bitSign]
    · simp [hb]
  have point (i : K) : s * (bitSign ℓ i * columnPart hK d F g ℓ e s z y b i) =
      baseMean z y * χ i - (if b = 0 ∧ i = 0 then baseMean z y else 0) * χ i +
      r*z.H b * (tagKernel d hK F g b i 0 * χ i) + r*z.T b * (tagKernel d hK F g b i e * χ i) +
      s*z.M b * (restrictedRow d hK F g b e i * χ i) := by
    rw [mul_left_comm, column_expand hK d F g ℓ e z y he hs hsq ht b i]
    unfold χ
    ring
  apply mul_left_cancel₀ hs.ne'
  unfold signedPart
  rw [mul_sum]
  have hz : ∑ i, χ i = 0 := bitSign_sum ℓ e he
  simp only [point, sum_add_distrib, sum_sub_distrib, ← mul_sum, col, signed, corr, hz]
  have hr : 0 < r := by positivity
  field_simp
  ring

end KeyAlternating.Fast
