import KeyAlternating.Compact.OddTransferRows

/-!
# Perturbation of the compact leading map

Only the reverse correlations change the leading map. The signed row
accounts for all three, including the formerly vanishing channel.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) {s L D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

variable {Z : Type*} [NormedAddCommGroup Z] (decode : Z → Input I)
    (w : Z × (TestIndex I → ℝ))

lemma bit_entry (h : Reads decode) (he : ℓ e = 1) (hb : bit ≠ 0) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (target : Rows hK d F g e bit s D) (a : Bool) :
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
  simp only [readOutput, column_expand hK d F g ℓ e _ _ he hs hsq ht, hb, false_and,
    ite_false, sub_zero]
  apply le_trans _ (error_size w hd hs)
  rw [abs_le]
  unfold i at h₁ h₂ h₃
  constructor <;> linarith only [h₁, h₂, h₃, abs_le.mp (mean_error decode w),
    test_entry w (.inr (.inl (a,bit))), show 0 ≤ D*(1/s)*‖w‖ by positivity]

include hn in
/-- The two signed tests and the inverse correlations control the fifth coordinate. -/
lemma signed_entry (h : Reads decode) (he : ℓ e = 1) (hb : bit ≠ 0) (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (target : Rows hK d F g e bit s D) (hM : (decode w.1).M bit = -(decode w.1).M 0) :
    let z := decode w.1
    let o := readOutput ℓ e bit s z w.2 (columnPart hK d F g ℓ e s z w.2)
    |o.A - (z.T 0/2 - z.H bit/4 + z.T bit/4 - z.M 0/2)| ≤ rowError s D w := by
  have hw : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hd' : 0 ≤ D := by linarith
  have hy : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have h₀ := entry_error hd' hs target.col₀ ((h.other _ 0).trans hw)
  have h₁ := entry_error hd' hs target.col₁ ((h.height _ bit).trans hw)
  have h₂ := entry_error hd' hs target.col₂ ((h.other _ bit).trans hw)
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

variable (C : Channels K I)

include hn in
theorem perturb (hl : Fintype.card I = 2) (hb : bit ≠ 0) (he : ℓ e = 1)
    (hs : 0 < s) (hsq : s^2 = r)
    (ht : ∀ i, bitSign ℓ i = (Even.psi hK (e*i) : ℝ)) (hd : 1 ≤ D)
    (target : Rows hK d F g e bit s D)
    (w : (Fin 6 → ℝ) × (TestIndex I → ℝ)) :
    ‖(system hK d F g ℓ e bit s C leading oddInput (oddOutput bit)).next w - leading w.1‖ ≤
      rowError s D w := by
  have hz := entry_zero hK d F g ℓ e bit oddInput w odd_reads he hs hsq ht hd target.entry₀
    (Or.inr target.row₀)
  have ht₁ := bit_entry hK d F g ℓ e bit oddInput w odd_reads he hb hs hsq ht hd target true
  have ht₀ := bit_entry hK d F g ℓ e bit oddInput w odd_reads he hb hs hsq ht hd target false
  have ha := signed_entry hK hn d F g ℓ e bit oddInput w odd_reads he hb hs hsq ht hd target
    (by simp [oddInput,hb])
  simp only [oddInput, hb, ite_false, ite_true, ← sub_eq_add_neg] at hz ht₁ ht₀ ha
  have er := error_size w hd hs
  have h0 : 0 ≤ rowError s D w := (by positivity : 0 ≤ 5*(D*(1/s)*‖w‖) + 3*‖w.2‖).trans er
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · have hh : ({0,bit} : Finset I) = univ := eq_univ_of_card _ (by simp [hl, Ne.symm hb])
    change |(-(∑ b, (oddInput w.1).first w.2 b) / (Fintype.card I : ℝ)) -
      (-w.1 0 - (w.1 1 + w.1 2 + w.1 3)/2)| ≤ _
    rw [← hh, sum_pair (Ne.symm hb), hl]
    simp [Input.first, oddInput, hb]
    apply le_trans _ er
    rw [abs_le]
    constructor <;> linarith only [test_entry w (.inl (false,false,0)),
      test_entry w (.inl (true,false,0)), show 0 ≤ D*(1/s)*‖w‖ by positivity, norm_nonneg w.2]
  · exact ht₁
  · exact ht₀
  · exact hz
  · exact ha
  · simpa [system, oddOutput, leading, Function.update_apply, oddMap, readOutput, oddInput] using h0

end KeyAlternating.CompactOdd
