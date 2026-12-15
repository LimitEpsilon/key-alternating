import KeyAlternating.Expansion
import KeyAlternating.Components

/-!
# Error in the leading coordinates

The selected Walsh entries and autocorrelations control each coefficient of the leading maps.
All other inputs to these maps are tests on the data arrays.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) {s D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

/-- The sum with both signs gives the coefficient of the alternating constant. -/
noncomputable def bothSigns (b : I) :=
  ∑ i, restrictedRow d hK F g b e i * Even.psi hK (e*i)

/-- These coefficients occur in the update of the five nontrivial rows in odd dimension. -/
structure OddRows (s D : ℝ) : Prop where
  entry₀ : |r * tagKernel d hK F g 0 e e - 1| ≤ D*(1/s)
  entry₁ : ∀ i, i = 0 ∨ i = e → ∀ j, j = 0 ∨ j = e →
    |r * tagKernel d hK F g bit i j - 1| ≤ D*(1/s)
  row₀ : |s * restrictedRow d hK F g 0 e e - 1| ≤ D*(1/s)
  row₁ : ∀ i, i = 0 ∨ i = e → |s * restrictedRow d hK F g bit e i - 1| ≤ D*(1/s)
  col₀ : |backward d hK F g 0 e e / s| ≤ D*(1/s)
  col₁ : ∀ j, j = 0 ∨ j = e → |backward d hK F g bit e j / s - (-1/2)| ≤ D*(1/s)
  both : |(bothSigns hK d F g e 0 + bothSigns hK d F g e bit)/2 - (-1/2)| ≤ D*(1/s)

/-- A coefficient error acts on a single leading coordinate. -/
lemma entry_error {a c x u : ℝ} (hd : 0 ≤ D) (hs : 0 < s)
    (h : |a-c| ≤ D*(1/s)) (hx : |x| ≤ u) :
    -(D*(1/s)*u) ≤ (a-c)*x ∧ (a-c)*x ≤ D*(1/s)*u := by
  apply abs_le.mp
  rw [abs_mul]
  exact mul_le_mul h hx (abs_nonneg _) (by positivity)

variable {Z : Type*} [NormedAddCommGroup Z] (decode : Z → Input I)
    (w : Z × (TestIndex I → ℝ))

lemma test_entry (i : TestIndex I) : -‖w.2‖ ≤ w.2 i ∧ w.2 i ≤ ‖w.2‖ :=
  abs_le.mp (norm_le_pi_norm w.2 i)

lemma mean_error :
    |baseMean (decode w.1) w.2 - (decode w.1).p| ≤ 2*‖w.2‖ := by
  unfold baseMean
  rw [abs_le]
  constructor <;> linarith only [test_entry w (.inl (false,false,0)), test_entry w (.inl (true,false,0))]

/-- A bound for all selected entries and the first row. -/
noncomputable def rowError (s D : ℝ) (w : Z × (TestIndex I → ℝ)) :=
  (6*D+6)*(1/s * ‖w‖ + ‖w.2‖)

lemma error_size (hd : 1 ≤ D) (hs : 0 < s) :
    5*(D*(1/s)*‖w‖) + 3*‖w.2‖ ≤ rowError s D w := by
  unfold rowError
  nlinarith [show 0 ≤ D * (1/s) * ‖w‖ by positivity, show 0 ≤ D * ‖w.2‖ by positivity,
    show 0 ≤ 1/s * ‖w‖ by positivity, norm_nonneg w.2]

/-- The selected entry in channel 0 never uses the isolated mask. -/
lemma entry_zero (h : Reads decode) (he : ℓ e = 1) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (h₁ : |r * tagKernel d hK F g 0 e e - 1| ≤ D*(1/s))
    (h₂ : (decode w.1).M 0 = 0 ∨ |s * restrictedRow d hK F g 0 e e - 1| ≤ D*(1/s)) :
    let z := decode w.1
    let o := readOutput ℓ e bit s z w.2 (columnPart hK d F g ℓ e s z w.2)
    |o.h true 0 - (z.p + z.T 0 + z.M 0)| ≤ rowError s D w := by
  have he0 : e ≠ 0 := by intro hh; simp [hh] at he
  have hw : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have ht₁ := entry_error (by linarith : 0 ≤ D) hs h₁ ((h.other _ 0).trans hw)
  have ht₂ : |(s * restrictedRow d hK F g 0 e e - 1)*(decode w.1).M 0| ≤ D*(1/s)*‖w‖ := by
    rcases h₂ with hz|hz
    · rw [hz, mul_zero, abs_zero]; positivity
    exact abs_le.mpr (entry_error (by linarith) hs hz ((h.sign _ 0).trans hw))
  simp only [readOutput, ite_true, column_expand hK d F g ℓ e _ _ he hs hsq ht,
    h.origin, he0, and_false, ite_false, mul_zero, add_zero, sub_zero]
  apply le_trans _ (error_size w hd hs)
  rw [abs_le]
  constructor <;> linarith only [ht₁, abs_le.mp ht₂, abs_le.mp (mean_error decode w),
    test_entry w (.inr (.inl (true,0))), show 0 ≤ D*(1/s)*‖w‖ by positivity]

lemma entry_bit (h : Reads decode) (he : ℓ e = 1) (hb : bit ≠ 0) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (target : OddRows hK d F g e bit s D) (a : Bool) :
    let z := decode w.1
    let o := readOutput ℓ e bit s z w.2 (columnPart hK d F g ℓ e s z w.2)
    |o.h a bit - (z.p + z.H bit + z.T bit + z.M bit)| ≤ rowError s D w := by
  let i := if a then e else 0
  have hi : i = 0 ∨ i = e := by unfold i; split_ifs <;> simp
  have hw : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hd' : 0 ≤ D := by linarith
  have h₁ := entry_error hd' hs (target.entry₁ i hi 0 (Or.inl rfl)) ((h.height _ bit).trans hw)
  have h₂ := entry_error hd' hs (target.entry₁ i hi e (Or.inr rfl)) ((h.other _ bit).trans hw)
  have h₃ := entry_error hd' hs (target.row₁ i hi) ((h.sign _ bit).trans hw)
  simp only [readOutput, column_expand hK d F g ℓ e _ _ he hs hsq ht, hb, false_and, ite_false, sub_zero]
  apply le_trans _ (error_size w hd hs)
  rw [abs_le]
  unfold i at h₁ h₂ h₃
  constructor <;> linarith only [h₁, h₂, h₃, abs_le.mp (mean_error decode w),
    test_entry w (.inr (.inl (a,bit))), show 0 ≤ D*(1/s)*‖w‖ by positivity]

include hn in
/-- The two signed tests and the inverse correlations control the fifth coordinate. -/
lemma entry_signed (h : Reads decode) (he : ℓ e = 1) (hb : bit ≠ 0) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (target : OddRows hK d F g e bit s D) (hM : (decode w.1).M bit = -(decode w.1).M 0) :
    let z := decode w.1
    let o := readOutput ℓ e bit s z w.2 (columnPart hK d F g ℓ e s z w.2)
    |o.A - ((z.H bit + z.T bit)/4 - z.M 0/2)| ≤ rowError s D w := by
  have hw : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hd' : 0 ≤ D := by linarith
  have h₀ := entry_error hd' hs (show |backward d hK F g 0 e e / s - 0| ≤ D*(1/s) by
    rw [sub_zero]; exact target.col₀) ((h.other _ 0).trans hw)
  have h₁ := entry_error hd' hs (target.col₁ 0 (Or.inl rfl)) ((h.height _ bit).trans hw)
  have h₂ := entry_error hd' hs (target.col₁ e (Or.inr rfl)) ((h.other _ bit).trans hw)
  have h₃ := entry_error hd' hs target.both ((h.sign _ 0).trans hw)
  unfold bothSigns at h₃
  have h₄ : |baseMean (decode w.1) w.2 / s| ≤ 3*(D*(1/s)*‖w‖) := by
    have hm := abs_le.mp (mean_error decode w)
    have hp := abs_le.mp ((h.mean _).trans hw)
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have coeff : 3*(D*(1/s)*‖w‖)*s = 3*D*‖w‖ := by field_simp
    rw [coeff, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg w)]
  simp only [readOutput, signed_expand hK hn d F g ℓ e _ _ he hs hsq ht, h.origin,
    mul_zero, add_zero, hb, ite_false, ite_true, neg_zero, zero_div, zero_add, hM, neg_div]
  apply le_trans _ (error_size w hd hs)
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,abs_le.mp h₄,
    test_entry w (.inr (.inr 0)), test_entry w (.inr (.inr bit)), norm_nonneg w.2,
    show 0 ≤ D*(1/s)*‖w‖ by positivity]

end KeyAlternating.Fast
