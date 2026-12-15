import KeyAlternating.FlatColumn

/-!
# The means of the test rows

The constant input has two missing masks.
The selected entries bound the point tests. The forbidden difference bounds the signed tests.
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

/-- The bounds at nonisolated masks used by the point tests. -/
structure Selected (s D : ℝ) : Prop where
  gap : bit ≠ 0 → ∀ x, F x + F (x+e) ≠ e
  entries : ∀ b i, i = 0 ∨ i = e → ¬(b = 0 ∧ i = 0) →
    |r * tagKernel d hK F g b i 0| ≤ D ∧ |r * tagKernel d hK F g b i e| ≤ D ∧
    (bit ≠ 0 → |s * restrictedRow d hK F g b e i| ≤ D)

include hn in
lemma signed_col_le (b : I) (j : K) :
    |∑ i, tagKernel d hK F g b i j * bitSign ℓ i| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  rw [← tagKernel_col d hK hn F g b j]
  refine sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (by unfold tagKernel; positivity),
    show |bitSign ℓ i| = 1 by unfold bitSign; split_ifs <;> norm_num, mul_one]

include hn in
lemma signed_restricted_le (he : ℓ e = 1) (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ))
    (b : I) (gap : ∀ x, F x + F (x+e) ≠ e) :
    |∑ i, restrictedRow d hK F g b e i * bitSign ℓ i| ≤ 2 := by
  have ht' : Even.psi hK (e*e) = -1 := by
    have h := ht e
    simp [bitSign,he] at h
    exact_mod_cast h.symm
  have h : ∑ i, (∑ j, tagKernel d hK F g b i j * Even.psi hK (e*j)) * bitSign ℓ i = 0 := by
    simp only [ht, tag_gap d hK hn F g b e gap]
  simp only [remove_two d hK F g b e ht', add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, h,
    zero_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [signed_col_le hK hn d F g ℓ b 0, signed_col_le hK hn d F g ℓ b e]

include hn in
lemma flat_signed_bound (he : ℓ e = 1) (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ))
    (t : Selected hK d F g e bit s D) (b c : I) :
    |signedPart ℓ (remainder hK d F g ℓ e bit (flat c)) b| ≤ 5 := by
  obtain ⟨a,u,ha,hu,hbit,eq⟩ := flat_column ℓ e bit he b c
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  have hv : |(r-2)*a/r| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < r), div_le_iff₀ (by positivity), abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ha).trans ?_
    rw [abs_le]
    constructor <;> linarith
  have hδ : |∑ i, (if b = 0 ∧ i = 0 then (r-2)*a/r else 0) * bitSign ℓ i| ≤ 1 := by
    by_cases hb : b = 0
    · simp only [hb, true_and, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      simpa [bitSign] using hv
    · simp [hb]
  have hsign : |u * ∑ i, restrictedRow d hK F g b e i * bitSign ℓ i| ≤ 2 := by
    by_cases hb : bit = 0
    · simp [hbit hb]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
      (signed_restricted_le hK hn d F g ℓ e he ht b (t.gap hb))
  have point (i : K) : bitSign ℓ i * residual hK d F g b (truncated ℓ e a u) i =
      a * (2/r * bitSign ℓ i - tagKernel d hK F g b i 0 * bitSign ℓ i -
        tagKernel d hK F g b i e * bitSign ℓ i) + u * (restrictedRow d hK F g b e i * bitSign ℓ i) +
        (if b = 0 ∧ i = 0 then (r-2)*a/r else 0) * bitSign ℓ i := by
    rw [truncated_row hK hn d F g ℓ e he ht]; ring
  simp only [signedPart, remainder, WithLp.ofLp_toLp, eq, point, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, bitSign_sum ℓ e he, mul_zero, zero_sub]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hsign))
    hδ).trans (show 2+2+(1:ℝ) ≤ 5 by norm_num))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ((abs_sub _ _).trans ?_)
  rw [abs_neg]
  linarith [signed_col_le hK hn d F g ℓ b 0, signed_col_le hK hn d F g ℓ b e]

include hn in
lemma flat_entry_bound (he : ℓ e = 1) (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ))
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D)
    (t : Selected hK d F g e bit s D) (b c : I) (i : K) (hi : i = 0 ∨ i = e) :
    |s * remainder hK d F g ℓ e bit (flat c) b i| ≤ 5*D := by
  obtain ⟨a,u,ha,hu,hbit,eq⟩ := flat_column ℓ e bit he b c
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hs' : 0 < s := by linarith
  have hr : 0 < r := by positivity
  simp only [remainder, WithLp.ofLp_toLp, eq]
  by_cases h : b = 0 ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp only [residual, tag_origin d hK hn, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp [truncated]
    linarith
  obtain ⟨p,q,j⟩ := t.entries b i hi h
  have uj : |u * (s * restrictedRow d hK F g b e i)| ≤ D := by
    by_cases hb : bit = 0
    · rw [hbit hb, zero_mul, abs_zero]; linarith
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (j hb)
  rw [truncated_row hK hn d F g ℓ e he ht, ite_eq_right h, add_zero]
  have alg (x y z : ℝ) : s * (a*(2/r-x-y) + u*z) =
      a*((2-r*x-r*y)/s) + u*(s*z) := by rw [← hsq]; field_simp
  rw [alg]
  refine (abs_add_le _ _).trans ((add_le_add ?_ uj).trans
    (show 4*D+D ≤ 5*D by linarith))
  rw [abs_mul, abs_div, abs_of_pos hs']
  refine (mul_le_of_le_one_left (by positivity) ha).trans ((div_le_self (abs_nonneg _) hs).trans ?_)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp p, abs_le.mp q]

include hn in
/-- The test of a constant array has bounded norm independently of the word count. -/
theorem tests_flat (he : ℓ e = 1) (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ))
    (χ : K → ℝ) (hχ : OrthogonalHalf ℓ χ)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hd : 1 ≤ D)
    (t : Selected hK d F g e bit s D) (c : I) :
    ‖tests hK d F g ℓ e bit χ s (flat c)‖ ≤ 5*D := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  rcases i with a | ⟨i,b⟩ | b
  · exact (halfTest_flat ℓ e χ he hχ hs hsq c a).trans (by linarith)
  · exact flat_entry_bound hK hn d F g ℓ e bit he ht hs hsq hd t b c
      (if i then e else 0) (by split_ifs <;> simp)
  · exact (flat_signed_bound hK hn d F g ℓ e bit he ht t b c).trans (by linarith)

end KeyAlternating.Fast
