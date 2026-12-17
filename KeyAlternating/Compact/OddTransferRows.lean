import KeyAlternating.Compact.OddTransferTargets

/-!
# From the compact tag targets to the coefficients of the recurrence

The complete signed sums count the shared gaps. The two channels cancel
before the isolated mask is removed. Normalize all three reverse coefficients
around their new values before estimating the fifth row.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s L D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

/-- The estimates on the rows entering the six leading coordinates. -/
structure Rows (s D : ℝ) : Prop where
  entry₀ : |r * tagKernel d hK F g 0 e e - 1| ≤ D*(1/s)
  entry₁ : ∀ i, i = 0 ∨ i = e → ∀ j, j = 0 ∨ j = e →
    |r * tagKernel d hK F g bit i j - 1| ≤ D*(1/s)
  row₀ : |s * restrictedRow d hK F g 0 e e - 1| ≤ D*(1/s)
  row₁ : ∀ i, i = 0 ∨ i = e → |s * restrictedRow d hK F g bit e i - 1| ≤ D*(1/s)
  col₀ : |backward d hK F g 0 e e / s - 1| ≤ D*(1/s)
  col₁ : |backward d hK F g bit e 0 / s - 1/2| ≤ D*(1/s)
  col₂ : |backward d hK F g bit e e / s - (-1/2)| ≤ D*(1/s)
  both : |(bothSigns hK d F g e 0 + bothSigns hK d F g e bit)/2 - (-1/2)| ≤ D*(1/s)

include hn in
/-- The exact signed sum after removing the two input masks. -/
theorem bothSigns_eq (he : Even.psi hK (e*e) = -1) (b : I) :
    bothSigns hK d F g e b = gapWeight d hK F g e b +
      (backward d hK F g b e e - backward d hK F g b e 0) / r := by
  simp only [bothSigns, remove_two d hK F g b e he, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib]
  rw [tag_col_signed d hK hn F g b e 0, tag_col_signed d hK hn F g b e e]
  unfold gapWeight backward forward
  ring

include hn in
private lemma joint_row (he : Even.psi hK (e*e) = -1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D) (t : Targets hK d F g e bit s D) :
    |(bothSigns hK d F g e 0 + bothSigns hK d F g e bit)/2 - (-1/2)| ≤
      3*tolerance D*(1/s) := by
  have hr : 0 < r := by positivity
  have hs' : 0 < s := by linarith
  have hg := gap_cancel d hK F g e hn bit t.flip
  rw [bothSigns_eq hK hn d F g e he, bothSigns_eq hK hn d F g e he,
    backward_origin d hK hn F g e, eq_neg_of_add_eq_zero_left hg]
  have eq (v x y z : ℝ) :
      (-v+(x-r)/r+(v+(y-z)/r))/2 - (-1/2) = (x+y-z)/(2*r) := by field_simp; ring
  rw [eq, abs_div, abs_of_pos (by positivity : 0 < 2*r), div_le_iff₀ (by positivity), ← hsq]
  have e' : 3*tolerance D*(1/s)*(2*s^2) = 6*tolerance D*s := by field_simp; ring
  have hl : D ≤ tolerance D := by unfold tolerance; nlinarith
  rw [e', abs_le]
  constructor <;> linarith only [abs_le.mp t.col₀, abs_le.mp t.col₁, abs_le.mp t.col₂,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ tolerance D by linarith),hl,hd]

private lemma normalize (hs : 0 < s) (hd : 1 ≤ D) {x a : ℝ} (h : |x-a*s| ≤ D) :
    |x/s-a| ≤ 3*tolerance D*(1/s) := by
  rw [show x/s-a = (x-a*s)/s by field_simp, abs_div, abs_of_pos hs, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (h.trans (by unfold tolerance; nlinarith)) hs.le

include hn in
/-- The target tolerances imply simultaneous bounds for all rows of the leading matrix. -/
theorem toRows (he : Even.psi hK (e*e) = -1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D) (t : Targets hK d F g e bit s D) :
    Rows hK d F g e bit s (3*tolerance D) := by
  have hs' : 0 < s := by linarith
  have he0 : e ≠ 0 := by intro h; simp [h,Even.psi,chi] at he
  have hl : D ≤ tolerance D := by unfold tolerance; nlinarith
  have hpos : 0 < tolerance D := by linarith
  have h₀ := kernel_entry hK d F g hs hsq hd t.entry₀
  have h₁ := fun i hi j hj => kernel_entry hK d F g hs hsq hd (t.entry₁ i hi j hj)
  have bigger : tolerance D * (1/s) ≤ 3*tolerance D * (1/s) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcol : tagKernel d hK F g 0 e 0 = 0 := by
    rw [tag_transpose, tag_origin d hK hn, ite_eq_right he0]
  refine ⟨h₀.1.trans bigger, fun i hi j hj => (h₁ i hi j hj).1.trans bigger, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← div_eq_mul_one_div]
    exact forward_coefficient d hK hn F g 0 e he e hs' hsq (t.row₀.trans hl)
      (by rw [hcol, mul_zero, abs_zero]; exact hpos.le) h₀.2
  · intro i hi
    rw [← div_eq_mul_one_div]
    exact forward_coefficient d hK hn F g bit e he i hs' hsq ((t.row₁ i hi).trans hl)
      (h₁ i hi 0 (Or.inl rfl)).2 (h₁ i hi e (Or.inr rfl)).2
  · apply normalize hs' hd
    simpa using t.col₀
  · apply normalize hs' hd
    convert t.col₁ using 2
    ring
  · apply normalize hs' hd
    convert t.col₂ using 2
    ring
  · exact joint_row hK hn d F g e bit he hs hsq hd t

end KeyAlternating.CompactOdd
