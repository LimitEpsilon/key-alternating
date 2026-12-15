import KeyAlternating.Remainder

/-!
# The exceptional column

The mean of the column input is the first row sum.
The centered part splits into the data term and the contributions from the two special masks and the bit.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I)
    (s : ℝ) (W M H T : I → ℝ)
local notation "r" => (Fintype.card K : ℝ)

/-- The normalized input from the bit and the two special masks. -/
noncomputable def peaks (b : I) (j : K) :=
  M b * (if j = 0 ∨ j = e then 0 else bitSign ℓ j) +
    s * (if j = 0 then H b else if j = e then T b else 0)

/-- The part of the new column determined by the leading coordinates and the tests. -/
noncomputable def mainColumn : ArraySpace K I :=
  fun b => WithLp.toLp 2 fun i =>
    residual hK d F g b (peaks ℓ e s M H T b) i +
      (if b = 0 ∧ i = 0 then 0 else W b / s)

lemma peaks_energy (hs : s^2 = r) {u : ℝ} (b : I)
    (hM : |M b| ≤ u) (hH : |H b| ≤ u) (hT : |T b| ≤ u) :
    ∑ j, peaks ℓ e s M H T b j ^ 2 ≤ 3*r*u^2 := by
  have point (j : K) : peaks ℓ e s M H T b j ^ 2 ≤ u^2 +
      (if j = 0 then r*u^2 else 0) + (if j = e then r*u^2 else 0) := by
    have m := sq_le_sq.mpr (hM.trans (le_abs_self u))
    have h := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hH.trans (le_abs_self u)))
      (show 0 ≤ r by positivity)
    have t := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hT.trans (le_abs_self u)))
      (show 0 ≤ r by positivity)
    unfold peaks bitSign
    split_ifs <;> simp_all only [mul_zero, zero_add, add_zero, mul_pow, mul_one,
      mul_neg, neg_sq] <;> first | contradiction | nlinarith [show 0 ≤ r*u^2 by positivity]
  refine (sum_le_sum fun j _ => point j).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  exact le_of_eq (by ring)

include hn in
theorem mainColumn_bound (hsq : s^2 = r) (S : Finset K) {a γ : K} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (same : ∀ b x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x = cubic hK γ x))
    {L u : ℝ} (hS : (#S : ℝ) ≤ L*s) (hu : 0 ≤ u)
    (hh : H 0 = 0) (bound : ∀ b, |W b| ≤ u ∧ |M b| ≤ u ∧ |H b| ≤ u ∧ |T b| ≤ u) :
    ‖mainColumn hK d F g ℓ e s W M H T‖ ≤ Real.sqrt (6*(61+32*L^2)+2)*u := by
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  have hr' : 0 < r := by positivity
  have hS' : (#S : ℝ)^2 ≤ L^2*r := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hS 2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_
  obtain ⟨hw,hm,h₀,ht⟩ := bound b
  let v := residual hK d F g b (peaks ℓ e s M H T b)
  have hz : b = 0 → peaks ℓ e s M H T b 0 = 0 := fun hb => by simp [peaks,hb,hh]
  have vn : ∑ i, v i^2 ≤ 3*(61+32*L^2)*u^2 := by
    refine (tag_norm hK hn d F g b S ha hγ (same b) _ hz).trans ?_
    have hc : 1+(2*(30*r)+32*(#S : ℝ)^2) ≤ (61+32*L^2)*r := by linarith
    refine (mul_le_mul (div_le_div_of_nonneg_right hc (by positivity))
      (peaks_energy ℓ e s M H T hsq b hm h₀ ht) (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have point (i : K) : ‖mainColumn hK d F g ℓ e s W M H T b i‖^2 ≤
      2*(v i ^ 2 + u^2/r) := by
    simp only [mainColumn, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    change (v i + _)^2 ≤ _
    split_ifs
    · nlinarith [show 0 ≤ u^2/r by positivity]
    · have h : (W b/s)^2 ≤ u^2/r := by
        rw [div_pow, hsq]
        exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hw.trans (le_abs_self u))) hr'.le
      nlinarith [sq_nonneg (v i - W b/s)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  refine (sum_le_sum fun i _ => point i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hr'.ne']
  linarith

/-- The mean of the column input equals the contribution from the first row. -/
theorem column_mean (he : ℓ e = 1) (hs : 0 < s)
    (flip : ∀ (f : I → ℝ) b, f b + f (b+bit) = 2 / (Fintype.card I : ℝ) * ∑ c, f c)
    (v : State K I) (hE : ∀ b, v.E b + v.E (b+bit) = 0)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0) (b : I) :
    ∑ j, columnInput ℓ e bit v s b j = r * firstRow ℓ e bit v b := by
  let a := fun _ : K => (1:ℝ)
  have first : s * (∑ j, ordered ℓ e bit v a s 0 j b) = firstRow ℓ e bit v b := by
    simpa only [a, signedRow, one_mul, map_zero, special, ite_true, zero_add, firstRow,
      add_assoc] using signedRow_ordered ℓ e bit he flip v hE hp hq a a (fun _ => rfl)
        (fun _ => rfl) rfl hs 0 b
  simp only [← column_entry ℓ e bit v a he hE hp hq (fun _ => rfl) rfl hs, ← mul_sum]
  rw [← first]
  ring

/-- The normalized column is the sum of the two maps. -/
theorem split_column (hs : 0 < s) (hsq : s^2 = r) (v w : State K I)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (eq : ∀ i b, w.h i b = ∑ j, tagKernel d hK F g b i j * columnInput ℓ e bit v s b j)
    (mean : ∀ b, ∑ j, columnInput ℓ e bit v s b j = r * firstRow ℓ e bit v b) :
    arrayCoord s w.h = mainColumn hK d F g ℓ e s (firstRow ℓ e bit v)
      v.E (v.h 0) (fun b => v.h e (b+bit)) + remainder hK d F g ℓ e bit (v.data s) := by
  have hr : 0 < r := by positivity
  ext b i
  let P := peaks ℓ e s v.E (v.h 0) (fun b => v.h e (b+bit)) b
  let Q := columnData ℓ e bit (v.data s) b
  have p (j : K) : columnInput ℓ e bit v s b j / s = P j + Q j := by
    unfold P Q
    rw [columnData_state ℓ e bit v s hp hq]
    simp only [columnInput, peaks, ← hsq]
    field_simp
    ring
  have m : (∑ j, P j)/r + (∑ j, Q j)/r = firstRow ℓ e bit v b / s := by
    rw [← add_div, ← sum_add_distrib]
    simp only [← p, ← sum_div, mean]
    field_simp
  have u : w.h i b / s =
      (∑ j, tagKernel d hK F g b i j * P j) + ∑ j, tagKernel d hK F g b i j * Q j := by
    rw [eq, sum_div]
    simp only [mul_div_assoc, p, mul_add, sum_add_distrib]
  change w.h i b / s = residual hK d F g b P i +
    (if b = 0 ∧ i = 0 then 0 else firstRow ℓ e bit v b / s) + residual hK d F g b Q i
  unfold residual
  split_ifs <;> linarith

end KeyAlternating.Fast
