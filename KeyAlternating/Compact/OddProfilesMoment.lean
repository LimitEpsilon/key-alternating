import KeyAlternating.Compact.OddProfilesDefs

/-!
# A common trace-zero coefficient

Splitting a fixed sign weight into two level sets reduces its second moment
to the ordinary Parseval bound. The nonzero trace-zero elements still fill
at least a quarter of the field.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)

local notation "r" => (Fintype.card K : ℝ)

/-- A character sum on a fixed class with arbitrary prescribed signs. -/
noncomputable def signedBias (S : Finset K) (w : K → ℝ) (f : K → K) (a : K) : ℝ :=
  ∑ x ∈ S, w x * phase hK a f x

include hn in
private lemma signed_energy (S : Finset K) (w : K → ℝ) (f : K → K)
    (hw : Sign w) (hf : Few f) :
    ∑ a, signedBias hK S w f a ^ 2 ≤ 64*r^2 := by
  let P := S.filter fun x => w x = 1
  let Q := S.filter fun x => w x ≠ 1
  have eq (a : K) : signedBias hK S w f a = bias hK P f a - bias hK Q f a := by
    simp only [signedBias, bias, P, Q, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h : w x = 1 ∨ w x = -1 := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← sq_abs (w x), hw]
    rcases h with h|h <;> norm_num [h, phase]
  have each (a : K) : signedBias hK S w f a ^ 2 ≤
      2 * (bias hK P f a ^ 2 + bias hK Q f a ^ 2) := by
    rw [eq]
    nlinarith only [sq_nonneg (bias hK P f a + bias hK Q f a)]
  have total := sum_le_sum (s := univ) fun a _ => each a
  rw [← mul_sum, sum_add_distrib] at total
  linarith only [total, bias_energy hK hn P f hf, bias_energy hK hn Q f hf]

include hn in
/-- Simultaneously bound up to 56 weighted sums at a nonzero trace-zero coefficient. -/
theorem select_signed {I : Type*} [Fintype I] (S : I → Finset K)
    (w : I → K → ℝ) (f : I → K → K) (hI : Fintype.card I ≤ 56)
    (hw : ∀ i, Sign (w i)) (hf : ∀ i, Few (f i))
    {s : ℝ} (hs : 2 ≤ s) (hsq : s^2 = r) :
    ∃ γ : K, γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      ∀ i, |signedBias hK (S i) (w i) (f i) γ| ≤ 120*s := by
  let Z := univ.filter fun x : K => Gold.tr n x = 0
  let T := Z.erase 0
  have hr : 4 ≤ r := by nlinarith
  have card : r ≤ 4*(#T : ℝ) := by
    have size : 2 * (#Z : ℝ) = r := by exact_mod_cast Even.card_ker_tr' hK hn
    have hz : (0 : K) ∈ Z := by simp [Z, Gold.tr_zero]
    have drop : (#T : ℝ) + 1 = #Z := by exact_mod_cast card_erase_add_one hz
    linarith
  let c := fun i a => signedBias hK (S i) (w i) (f i) a ^ 2
  have pos (i : I) (a : K) : 0 ≤ c i a := sq_nonneg _
  by_contra! bad
  have lo (a : K) (ha : a ∈ T) : 14400*r ≤ ∑ i, c i a := by
    obtain ⟨i,hi⟩ := bad a (ne_of_mem_erase ha) (mem_filter.mp (mem_of_mem_erase ha)).2
    refine le_trans ?_ (single_le_sum (fun j _ => pos j a) (mem_univ i))
    dsimp only [c]
    have sq := mul_self_le_mul_self (by linarith : 0 ≤ 120*s) hi.le
    rw [← pow_two, ← pow_two, sq_abs] at sq
    nlinarith only [sq, hsq]
  have both := (sum_le_sum lo).trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun a _ _ => sum_nonneg (fun i _ => pos i a)))
  rw [sum_const, nsmul_eq_mul, sum_comm] at both
  have high := both.trans (sum_le_sum fun i _ =>
    signed_energy hK hn (S i) (w i) (f i) (hw i) (hf i))
  rw [sum_const, card_univ, nsmul_eq_mul] at high
  have hi : (Fintype.card I : ℝ) ≤ 56 := by exact_mod_cast hI
  have zero : 0 < r := by positivity
  nlinarith only [high, mul_le_mul_of_nonneg_right hi (sq_nonneg r),
    mul_le_mul_of_nonneg_right card zero.le, sq_pos_of_pos zero]

end KeyAlternating.CompactOdd
