import KeyAlternating.InitialTag

/-!
# Changing the correlation of two balanced signs

As long as the correlation lies strictly between its extremes, all four pairs of signs occur.
One swap changes the correlation by 4 in either direction.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K] [Module (ZMod 2) K]
    (ℓ : Dual (ZMod 2) K) (F : Equiv.Perm K)
local notation "r" => (Fintype.card K : ℝ)

/-- A prescribed pair of signs occurs whenever the signs are balanced and not proportional. -/
lemma signs_occur (hl : ℓ ≠ 0) (h : |tagCorrelation ℓ F| < r)
    {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
    ∃ x, (chi (ℓ x) : ℝ) = a ∧ (chi (ℓ (F x)) : ℝ) = b := by
  let X := fun x => (chi (ℓ x) : ℝ)
  have zero : ∑ x, X x = 0 := by simp [X, ← Int.cast_sum, sum_chi, hl]
  have zero' : ∑ x, X (F x) = 0 := (Equiv.sum_comp F X).trans zero
  have p : 0 < r + (a*b)*tagCorrelation ℓ F := by
    have u : |a*b*tagCorrelation ℓ F| < r := by rwa [abs_mul, abs_mul, ha, hb, one_mul, one_mul]
    linarith [(abs_lt.mp u).1]
  have eq : ∑ x, (1+a*X x)*(1+b*X (F x)) = r + (a*b)*tagCorrelation ℓ F := by
    have one (x : K) : (1+a*X x)*(1+b*X (F x)) =
        1 + a*X x + b*X (F x) + a*b*(X x*X (F x)) := by ring
    simp only [one,sum_add_distrib,← mul_sum,zero,zero',sum_const,card_univ,nsmul_eq_mul,
      mul_one,mul_zero,add_zero]
    rfl
  have signs (x : K) : |X x| = 1 := by unfold X chi; split_ifs <;> norm_num
  have alt {v t : ℝ} (hv : |v| = 1) (ht : |t| = 1) (hn : v ≠ t) : 1+t*v = 0 := by
    have eq := (sq_eq_sq_iff_eq_or_eq_neg.mp (show v^2 = t^2 by rw [← sq_abs v, ← sq_abs t, hv, ht])).resolve_left hn
    rw [eq,mul_neg,← sq,← sq_abs t,ht]
    norm_num
  by_contra! no
  have van : ∑ x, (1+a*X x)*(1+b*X (F x)) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : X x = a
    · rw [alt (signs (F x)) hb (no x hx), mul_zero]
    rw [alt (signs x) ha hx, zero_mul]
  linarith

/-- Swap two images with opposite signs on both sides. -/
lemma shift_correlation (hl : ℓ ≠ 0) (h : |tagCorrelation ℓ F| < r)
    {t : ℝ} (ht : |t| = 1) :
    ∃ x y, tagCorrelation ℓ ((Equiv.swap x y).trans F) = tagCorrelation ℓ F - 4*t := by
  obtain ⟨x,hx,hx'⟩ := signs_occur ℓ F hl h (abs_one : |(1:ℝ)| = 1) ht
  obtain ⟨y,hy,hy'⟩ := signs_occur ℓ F hl h (show |(-1:ℝ)| = 1 by norm_num)
    (show |-t| = 1 by rwa [abs_neg])
  have hxy : x ≠ y := by intro eq; rw [eq] at hx; linarith
  refine ⟨x,y,?_⟩
  have point (z : K) : (chi (ℓ z) : ℝ) * chi (ℓ (((Equiv.swap x y).trans F) z)) =
      (chi (ℓ z) : ℝ) * chi (ℓ (F z)) - (if z = x then 2*t else 0) -
        (if z = y then 2*t else 0) := by
    by_cases h₁ : z = x
    · simp only [h₁, Equiv.trans_apply, Equiv.swap_apply_left, hx, hx', hy',
        ite_true, ite_eq_right hxy]
      ring
    by_cases h₂ : z = y
    · simp only [h₂, Equiv.trans_apply, Equiv.swap_apply_right, hy, hy', hx',
        ite_true, ite_eq_right (Ne.symm hxy)]
      ring
    simp [h₁,h₂,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp only [tagCorrelation, point, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Each step reduces the distance to the target by 4 until it is at most 4. -/
theorem adjust_correlation (hl : ℓ ≠ 0) {s : ℝ} (hs : 0 ≤ s) (m : ℕ)
    (large : s+4*(m+1 : ℝ) < r) (h : |tagCorrelation ℓ F - s| ≤ 4*(m+1 : ℝ)) :
    ∃ (G : Equiv.Perm K) (S : Finset K), #S ≤ 2*m ∧
      (∀ z, z ∉ S → G z = F z) ∧ |tagCorrelation ℓ G - s| ≤ 4 := by
  induction m generalizing F with
  | zero => exact ⟨F,∅,by simp,by simp,by simpa using h⟩
  | succ m ih =>
    by_cases near : |tagCorrelation ℓ F - s| ≤ 4
    · exact ⟨F,∅,by simp,by simp,near⟩
    push_cast at large h
    have hh : |tagCorrelation ℓ F| < r := by
      rw [abs_lt]
      constructor <;> linarith [abs_le.mp h]
    let t : ℝ := if s ≤ tagCorrelation ℓ F then 1 else -1
    have ht : |t| = 1 := by unfold t; split_ifs <;> norm_num
    obtain ⟨x,y,he⟩ := shift_correlation ℓ F hl hh ht
    have step : |tagCorrelation ℓ ((Equiv.swap x y).trans F) - s| ≤ 4*(m+1 : ℝ) := by
      rw [he, abs_le]
      unfold t
      rw [abs_le] at near h
      have hm : 0 ≤ (m:ℝ) := by positivity
      rw [not_and_or] at near
      rcases near with h'|h' <;> split_ifs <;> constructor <;> linarith
    obtain ⟨G,S,hS,hg,hc⟩ := ih _ (by linarith) step
    refine ⟨G,insert x (insert y S),?_,?_,hc⟩
    · have h₁ := card_insert_le x (insert y S)
      have h₂ := card_insert_le y S
      omega
    · intro z hz
      simp only [mem_insert, not_or] at hz
      rw [hg z hz.2.2, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hz.1 hz.2.1]

end KeyAlternating.Fast
