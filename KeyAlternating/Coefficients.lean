import KeyAlternating.TagCorrelation

/-!
# The coefficients of the constant term

Removing two masks changes each signed row sum by two entries.
The sum with both signs also loses the isolated entry at the origin.
This entry gives the coefficient `-1/2` in the odd case.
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
variable (e : K) {s C : ℝ}

/-- The signed row sum after removing 0 and `e`. -/
noncomputable def restrictedRow (i : K) :=
  ∑ j, tagKernel d hK F g b i j * (if j = 0 ∨ j = e then 0 else (Even.psi hK (e*j) : ℝ))

/-- The forward autocorrelation at the chosen difference. -/
noncomputable def forward (i : K) :=
  ∑ x, tagCharacter d hK F g b i x * tagCharacter d hK F g b i (x+e)

/-- The reverse autocorrelation at the chosen difference. -/
noncomputable def backward (j : K) :=
  forward d hK F.symm (g ∘ F.symm) b e j

lemma remove_two (he : Even.psi hK (e*e) = -1) (i : K) :
    restrictedRow d hK F g b e i = (∑ j, tagKernel d hK F g b i j * Even.psi hK (e*j)) -
      tagKernel d hK F g b i 0 + tagKernel d hK F g b i e := by
  have h0 : Even.psi hK 0 = 1 := by simp [Even.psi, chi]
  have he0 : e ≠ 0 := by intro h; simp [h,h0] at he
  have eq (j : K) : (if j = 0 ∨ j = e then 0 else (Even.psi hK (e*j) : ℝ)) =
      (Even.psi hK (e*j) : ℝ) - (if j = 0 then 1 else 0) + (if j = e then 1 else 0) := by
    by_cases h : j = 0
    · simp [h, h0, Ne.symm he0]
    by_cases h' : j = e
    · simp [h', he, he0]
    simp [h,h']
  simp only [restrictedRow, eq, mul_add, mul_sub, mul_ite, mul_one, mul_zero, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

include hn in
/-- The signed sum with both masks removed depends on two reverse autocorrelations. -/
theorem restricted_sum (he : Even.psi hK (e*e) = -1) (gap : ∀ x, F x + F (x+e) ≠ e) :
    ∑ i, restrictedRow d hK F g b e i * Even.psi hK (e*i) =
      (backward d hK F g b e e - backward d hK F g b e 0) / r := by
  simp only [remove_two d hK F g b e he, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [tag_gap d hK hn F g b e gap, tag_col_signed d hK hn F g b e 0,
    tag_col_signed d hK hn F g b e e]
  unfold backward forward
  ring

include hn in
lemma backward_origin : backward d hK F g 0 e 0 = r := by
  have hr : 0 < r := by positivity
  have h := tag_col_signed d hK hn F g 0 e 0
  have hh (i : K) : tagKernel d hK F g 0 i 0 = if i = 0 then 1 else 0 := by
    rw [tag_transpose, tag_origin d hK hn]
  have h0 : Even.psi hK 0 = 1 := by simp [Even.psi, chi]
  simp only [hh, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_zero,
    h0, Int.cast_one] at h
  exact ((div_eq_iff hr.ne').mp h.symm).trans (one_mul _)

include hn in
/-- The three reverse correlation bounds control the coefficient of `E` in the fifth row. -/
theorem fifth_coefficient (he : Even.psi hK (e*e) = -1) (gap : ∀ x, F x + F (x+e) ≠ e)
    (hs : 0 < s) (hsq : s^2 = r)
    (h₀ : |backward d hK F g 0 e e| ≤ C*s) (h₁ : |backward d hK F g b e e| ≤ C*s)
    (h₂ : |backward d hK F g b e 0| ≤ C*s) :
    |(∑ i, (restrictedRow d hK F g 0 e i + restrictedRow d hK F g b e i) *
      Even.psi hK (e*i)) / 2 - (-1/2)| ≤ 3*C/(2*s) := by
  have hr : 0 < r := by positivity
  simp only [add_mul, sum_add_distrib, restricted_sum d hK hn F g _ e he gap,
    backward_origin d hK hn F g e]
  rw [show ∀ x y z : ℝ, ((x-r)/r+(y-z)/r)/2-(-1/2) = (x+y-z)/(2*r) by
    intros; field_simp; ring, abs_div, abs_of_pos (by positivity : 0 < 2*r)]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) (by positivity)).trans ?_
  rw [← hsq]
  field_simp
  linarith

include hn in
/-- The forward correlation and the two entries control the coefficient in a selected row. -/
theorem forward_coefficient (he : Even.psi hK (e*e) = -1) (i : K)
    (hs : 0 < s) (hsq : s^2 = r) (ha : |forward d hK F g b e i - s| ≤ C)
    (h₀ : |r * tagKernel d hK F g b i 0| ≤ C)
    (h₁ : |r * tagKernel d hK F g b i e| ≤ C) :
    |s * restrictedRow d hK F g b e i - 1| ≤ 3*C/s := by
  rw [remove_two d hK F g b e he, tag_row_signed d hK hn F g b e i]
  have eq (x y z : ℝ) : s * (x/r-y+z)-1 = ((x-s)-r*y+r*z)/s := by
    rw [← hsq]
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ha h₀)) h₁)).trans (le_of_eq (by ring))

/-- Squaring an amplitude near `s` gives a scaled entry near 1. -/
lemma scaled_entry (hs : 1 ≤ s) {x : ℝ} (h : |x-s| ≤ C) :
    |s^2 * (x / s^2)^2 - 1| ≤ C*(2+C)/s := by
  have hc := (abs_nonneg _).trans h
  have hp : 0 < s := by linarith
  have hx : |x+s| ≤ (2+C)*s := by
    rw [show x+s = x-s + 2*s by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < 2*s)]
    nlinarith
  rw [show s^2 * (x / s^2)^2 - 1 = (x-s)*(x+s)/s^2 by field_simp; ring, abs_div,
    abs_mul, abs_of_pos (by positivity : 0 < s^2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul h hx (abs_nonneg _) hc)
    (by positivity)).trans ?_
  field_simp
  exact le_rfl

end KeyAlternating.Fast
