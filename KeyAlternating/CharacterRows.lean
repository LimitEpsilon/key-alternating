import KeyAlternating.SignedInverse
import KeyAlternating.Pairing
import KeyAlternating.Averaging

/-!
# Character rows in the signed difference table

A cubic polynomial bounds the number of repetitions of each row.
Grouping equal rows and applying Walsh inversion gives a bound on the sum of squares.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)
local notation "E" => (univ.erase (0 : K))

/-- Each row occurs at most 3 times. The same bound works when one coefficient is 0. -/
lemma row_count (γ c : K) (h : γ ≠ 0 ∨ c ≠ 0) (t : K) :
    #{i ∈ E | γ*i^2 + c*i⁻¹ = t} ≤ 3 := by
  have hb : (c,t,γ) ≠ (0 : K × K × K) := by simp [Prod.mk_eq_zero]; tauto
  refine le_trans ?_ (roots_le (c,t,γ) hb)
  apply card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  have hi0 := ne_of_mem_erase hi
  change c*i+t*i^2+γ*i^4 = 0
  rw [← ht, add_mul, mul_assoc c, show i⁻¹*i^2 = i by field_simp]
  rw [show c*i+(γ*i^2*i^2+c*i)+γ*i^4 = (c*i+c*i)+(γ*i^4+γ*i^4) by ring]
  simp [CharTwo.add_self_eq_zero]

include hn in
/-- Parseval's identity with an arbitrary order of the output characters. -/
lemma char_energy (f : K → ℝ) :
    ∑ j, (∑ t, f t * (Even.psi hK (t*j⁻¹) : ℝ))^2 = r * ∑ t, f t^2 := by
  have ha := energy (traceDual hK hn).toEquiv f
  rw [← Equiv.sum_comp (Equiv.inv K)
    (fun j => transform (traceDual hK hn).toEquiv f j ^ 2)] at ha
  refine Eq.trans ?_ ha
  apply sum_congr rfl
  intro j _
  simp only [transform, Equiv.inv_apply, mul_comm _ (j⁻¹)]
  rfl

include hn in
/-- A matrix of character rows with multiplicity at most 3 has squared norm at most `3*r`. -/
theorem character_rows (g : K → K) (hg : ∀ t, #{i ∈ E | g i = t} ≤ 3) (f : K → ℝ) :
    ∑ j, (∑ i ∈ E, f i * Even.psi hK (g i * j⁻¹))^2 ≤
      3*r * ∑ i ∈ E, f i^2 := by
  let G := fun t => ∑ i ∈ (E).filter (fun i => g i = t), f i
  have bound (t : K) : G t ^ 2 ≤ 3 * ∑ i ∈ (E).filter (fun i => g i = t), f i^2 := by
    have h := sum_mul_sq_le_sq_mul_sq ((E).filter fun i => g i = t)
      (fun _ => (1:ℝ)) f
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg t) (by positivity))
  have eq (j : K) : ∑ i ∈ E, f i * (Even.psi hK (g i * j⁻¹) : ℝ) =
      ∑ t, G t * Even.psi hK (t*j⁻¹) := by
    simp only [G, sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := univ)]
    simp only [sum_ite_eq, mem_univ, ite_true]
  simp only [eq]
  rw [char_energy hK hn]
  have hh := sum_le_sum (s := univ) (fun t _ => bound t)
  simp only [← mul_sum, sum_filter] at hh
  rw [sum_comm (s := univ) (t := E)] at hh
  simp only [sum_ite_eq, mem_univ, ite_true] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r)).trans (le_of_eq (by ring))

include hn in
/-- The two character matrices in the signed count satisfy the same norm bound. -/
theorem signed_energy {γ : K} (hγ : γ ≠ 0) (f : K → ℝ) :
    ∑ j ∈ E, (∑ i ∈ E, f i * signedCount (Even.invPerm K) (cubic hK γ) i j)^2 ≤
      30*r * ∑ i ∈ E, f i^2 := by
  let w := fun i => f i * cubic hK γ i
  let A := fun c j => ∑ i ∈ E, w i * (Even.psi hK ((γ*i^2 + c*i⁻¹)*j⁻¹) : ℝ)
  have w2 (i : K) : w i ^ 2 = f i ^ 2 := by
    have e : cubic hK γ i ^ 2 = 1 := by unfold cubic Even.psi chi; split_ifs <;> norm_num
    rw [show w i = _ from rfl, mul_pow, e, mul_one]
  have upper (c : K) : ∑ j ∈ E, A c j^2 ≤ 3*r * ∑ i ∈ E, f i^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    simpa only [w2] using character_rows hK hn (fun i => γ*i^2+c*i⁻¹)
      (row_count γ c (Or.inl hγ)) w
  have point (j : K) (hj : j ∈ E) :
      (∑ i ∈ E, f i * signedCount (Even.invPerm K) (cubic hK γ) i j)^2 ≤
        3*(A 0 j ^ 2 + A 1 j ^ 2 + 4*f (j⁻¹)^2) := by
    have h₀ := ne_of_mem_erase hj
    have eq : ∑ i ∈ E, f i * signedCount (Even.invPerm K) (cubic hK γ) i j =
        A 0 j + A 1 j + 2*w (j⁻¹) := by
      have single : 2*w (j⁻¹) = ∑ i ∈ E, if i = j⁻¹ then 2*w i else 0 := by
        simp [sum_ite_eq', h₀]
      rw [single]
      unfold A
      simp only [← sum_add_distrib, one_mul, zero_mul, add_zero]
      apply sum_congr rfl
      intro i hi
      rw [signed_inverse hK hn γ (ne_of_mem_erase hi) h₀]
      unfold w
      split_ifs <;> ring
    rw [eq, ← w2]
    nlinarith [sq_nonneg (A 0 j - A 1 j), sq_nonneg (A 0 j - 2*w j⁻¹),
      sq_nonneg (A 1 j - 2*w j⁻¹)]
  have e : ∑ j ∈ E, f j⁻¹ ^ 2 = ∑ j ∈ E, f j ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), inv_zero]
    exact congrArg (· - f 0 ^ 2) (Equiv.sum_comp (Equiv.inv K) (fun j => f j^2))
  refine (sum_le_sum point).trans ?_
  simp only [← mul_sum, sum_add_distrib, e]
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  nlinarith [upper 0, upper 1, mul_le_mul_of_nonneg_right hr
    (show 0 ≤ ∑ i ∈ E, f i^2 by positivity)]

include hK hn in
/-- In the constant channel subtract the matrix of ones before estimating the norm. -/
theorem unsigned_energy (f : K → ℝ) :
    ∑ j ∈ E, (∑ i ∈ E, f i * (signedCount (Even.invPerm K) (fun _ => 1) i j - 1))^2 ≤
      30*r * ∑ i ∈ E, f i^2 := by
  let A := fun j => ∑ i ∈ E, f i * (Even.psi hK (i⁻¹*j⁻¹) : ℝ)
  have upper : ∑ j ∈ E, A j^2 ≤ 3*r * ∑ i ∈ E, f i^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    have h (t : K) : #{i ∈ E | i⁻¹ = t} ≤ 3 := by
      simpa using row_count (0:K) 1 (Or.inr one_ne_zero) t
    exact character_rows hK hn (fun i => i⁻¹) h f
  have point (j : K) (hj : j ∈ E) :
      (∑ i ∈ E, f i * (signedCount (Even.invPerm K) (fun _ => 1) i j - 1))^2 ≤
        2*(A j ^ 2 + 4*f (j⁻¹)^2) := by
    have h₀ := ne_of_mem_erase hj
    have eq : ∑ i ∈ E, f i * (signedCount (Even.invPerm K) (fun _ => 1) i j - 1) =
        A j + 2*f (j⁻¹) := by
      have single : 2*f (j⁻¹) = ∑ i ∈ E, if i = j⁻¹ then 2*f i else 0 := by
        simp [sum_ite_eq', h₀]
      rw [single]
      unfold A
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hh : signedCount (Even.invPerm K) (fun _ => 1) i j =
          ddt (Even.invPerm K) i j := by simp [signedCount, ddt]
      rw [hh, Even.ddt_inv_psi hK hn (ne_of_mem_erase hi) h₀]
      split_ifs <;> ring
    rw [eq]
    nlinarith [sq_nonneg (A j - 2*f j⁻¹)]
  have e : ∑ j ∈ E, f j⁻¹ ^ 2 = ∑ j ∈ E, f j ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), inv_zero]
    exact congrArg (· - f 0 ^ 2) (Equiv.sum_comp (Equiv.inv K) (fun j => f j^2))
  refine (sum_le_sum point).trans ?_
  simp only [← mul_sum, sum_add_distrib, e]
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  have hf : 0 ≤ ∑ i ∈ E, f i^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hr hf]

end KeyAlternating.Fast
