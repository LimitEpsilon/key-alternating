import KeyAlternating.ErrorRows

/-!
# From sign sums to the leading coefficients

The tolerances in the sign sums are absolute constants.
After normalization each coefficient has error at most a constant divided by the square root of the word count.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

/-- The unnormalized Walsh coefficient of one channel of the tag permutation. -/
noncomputable def tagAmplitude (b : I) (i j : K) :=
  ∑ v, (chi (d b (g v)) : ℝ) * Even.psi hK (i * F v + j*v)

/-- The targets on the five Walsh coefficients and the six correlations in odd dimension. -/
structure OddTargets (s D : ℝ) : Prop where
  gap : ∀ x, F x + F (x+e) ≠ e
  entry₀ : |tagAmplitude hK d F g 0 e e - s| ≤ D
  entry₁ : ∀ i, i = 0 ∨ i = e → ∀ j, j = 0 ∨ j = e → |tagAmplitude hK d F g bit i j - s| ≤ D
  row₀ : |forward d hK F g 0 e e - s| ≤ D
  row₁ : ∀ i, i = 0 ∨ i = e → |forward d hK F g bit e i - s| ≤ D
  col₀ : |backward d hK F g 0 e e| ≤ D
  col₁ : ∀ j, j = 0 ∨ j = e → |backward d hK F g bit e j + s/2| ≤ D

def tolerance (D : ℝ) := 1+D*(2+D)

lemma kernel_entry (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D) {b : I} {i j : K}
    (h : |tagAmplitude hK d F g b i j - s| ≤ D) :
    |r * tagKernel d hK F g b i j - 1| ≤ tolerance D * (1/s) ∧
    |r * tagKernel d hK F g b i j| ≤ tolerance D := by
  have p := scaled_entry hs h
  rw [hsq] at p
  have hs' : 0 < s := by linarith
  have hu : D*(2+D)/s ≤ D*(2+D) := div_le_self (by positivity) hs
  change |r * (tagAmplitude hK d F g b i j / r)^2 - 1| ≤ _ ∧
    |r * (tagAmplitude hK d F g b i j / r)^2| ≤ _
  unfold tolerance
  constructor
  · rw [← div_eq_mul_one_div]
    exact p.trans (div_le_div_of_nonneg_right (by linarith) hs'.le)
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp p]

include hn in
/-- The target tolerances imply simultaneous bounds for all rows of the leading matrix. -/
theorem rows_of_targets (he : Even.psi hK (e*e) = -1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D) (t : OddTargets hK d F g e bit s D) :
    OddRows hK d F g e bit s (3*tolerance D) := by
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
  have inv (j : K) (hj : j = 0 ∨ j = e) :
      |backward d hK F g bit e j| ≤ (2*tolerance D)*s := by
    have hx := abs_le.mp (t.col₁ j hj)
    rw [abs_le]
    have u := mul_le_mul_of_nonneg_left hs hpos.le
    have v := mul_le_mul_of_nonneg_right (show 1 ≤ tolerance D by linarith) hs'.le
    constructor <;> linarith
  refine ⟨h₀.1.trans bigger, fun i hi j hj => (h₁ i hi j hj).1.trans bigger, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← div_eq_mul_one_div]
    exact forward_coefficient d hK hn F g 0 e he e hs' hsq (t.row₀.trans hl)
      (by rw [hcol, mul_zero, abs_zero]; exact hpos.le) h₀.2
  · intro i hi
    rw [← div_eq_mul_one_div]
    exact forward_coefficient d hK hn F g bit e he i hs' hsq ((t.row₁ i hi).trans hl)
      (h₁ i hi 0 (Or.inl rfl)).2 (h₁ i hi e (Or.inr rfl)).2
  · rw [abs_div, abs_of_pos hs', ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (t.col₀.trans (by linarith)) hs'.le
  · intro j hj
    have eq (x : ℝ) : x/s - (-1/2) = (x+s/2)/s := by field_simp; ring
    rw [eq, abs_div, abs_of_pos hs', ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right ((t.col₁ j hj).trans (by linarith)) hs'.le
  · have h : |backward d hK F g 0 e e| ≤ (2*tolerance D)*s :=
      t.col₀.trans (by nlinarith)
    have p := fifth_coefficient d hK hn F g bit e he t.gap hs' hsq h
      (inv e (Or.inr rfl)) (inv 0 (Or.inl rfl))
    simp only [add_mul, sum_add_distrib] at p
    unfold bothSigns
    refine p.trans (le_of_eq ?_)
    ring

end KeyAlternating.Fast
