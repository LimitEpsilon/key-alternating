import KeyAlternating.TagNorm
import KeyAlternating.TagChoice

/-!
# An initial tag for even dimension

The sign sum for inversion is a Walsh coefficient at the squared mask.
Its second moment gives a mask of trace 1 with a small sign sum.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

/-- The substitution `j = (e*x)⁻¹` gives a Walsh coefficient. -/
theorem inv_correlation {e : K} (he : e ≠ 0) :
    tagCorrelation (traceDual hK hn e) (Even.invPerm K) =
      wordTransform hK (fun j => Even.psi hK j⁻¹) (e^2) := by
  let T := (Equiv.mulLeft₀ e he).trans (Equiv.inv K)
  unfold wordTransform
  rw [← Equiv.sum_comp T]
  apply sum_congr rfl
  intro x _
  have hx : T x = (e*x)⁻¹ := rfl
  have e₁ : e^2 * (e*x)⁻¹ = e*x⁻¹ := by
    rw [mul_inv, ← mul_assoc, sq, mul_assoc e e, mul_inv_cancel₀ he, mul_one]
  simp only [hx, inv_inv, e₁]
  rfl

/-- The squaring map permutes a finite field of characteristic 2. -/
noncomputable def squareOrder (K : Type*) [Field K] [Fintype K] [CharP K 2] : Equiv.Perm K :=
  Equiv.ofBijective (fun x => x^2) (Function.Injective.bijective_of_finite (by
    intro x y h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact h
    simpa [CharTwo.neg_eq] using h))

/-- At least one mask of trace 1 gives correlation of magnitude at most `2*s`. -/
theorem initial_even {s : ℝ} (hs : 0 < s) (hsq : s^2 = r) :
    ∃ e, traceDual hK hn e e = 1 ∧
      |tagCorrelation (traceDual hK hn e) (Even.invPerm K)| ≤ 2*s := by
  let f : K → ℝ := fun j => Even.psi hK j⁻¹
  let A := fun e => wordTransform hK f (e^2)
  have hf (j : K) : f j ^ 2 = 1 := by unfold f Even.psi chi; split_ifs <;> norm_num
  have energy : ∑ e, A e ^ 2 = r*r := by
    refine (Equiv.sum_comp (squareOrder K) (fun z => wordTransform hK f z ^ 2)).trans ?_
    simp only [word_energy hK hn, hf, sum_const, card_univ, nsmul_eq_mul, mul_one]
  let good := univ.filter (fun e : K => ¬Gold.tr n e = 0)
  have count : 2 * (#good : ℝ) = r := by
    have hh := Even.card_ker_tr' hK hn
    have h := card_filter_add_card_filter_not (s := (univ : Finset K)) (p := fun e => Gold.tr n e = 0)
    rw [card_univ] at h
    have q : 2 * #good = Fintype.card K := by unfold good; omega
    exact_mod_cast q
  have hr : 0 < r := by positivity
  have p : ∃ e ∈ good, A e ^ 2 ≤ (2*s)^2 := by
    by_contra! h
    have low := sum_le_sum (fun e (he : e ∈ good) => (h e he).le)
    have u := low.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans energy.le)
    rw [sum_const, nsmul_eq_mul, mul_pow, hsq] at u
    nlinarith [congrArg (· * r) count]
  obtain ⟨e,he,hh⟩ := p
  have ht := (mem_filter.mp he).2
  have h0 : e ≠ 0 := by intro h; simp [h,Gold.tr_zero] at ht
  refine ⟨e,?_,?_⟩
  · simp [traceDual_apply, Gold.trForm, ← sq, Gold.tr_sq hK, ht]
  · rw [inv_correlation hK hn h0]
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hh) (by positivity)

end KeyAlternating.Fast
