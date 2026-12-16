import KeyAlternating.Duality
import KeyAlternating.Pairing

/-!
# Non-crooked optimal permutations in every odd dimension at least five

The column of the cube difference table at output difference 1 has
indicator Tr(1/x³). Weighting it by x³ and summing in the field gives 1.
The same moment of any binary linear form is zero, so this column cannot
be the complement of a hyperplane.
-/

open Finset

namespace KeyAlternating.Gold

variable {K : Type*} [Field K] [Fintype K]
    {n : ℕ} (hK : Fintype.card K = 2^n)

include hK

/-- Each term of x³ Tr(tx) has positive degree strictly below the order
of the multiplicative group. -/
lemma linear_moment (hn : 5 ≤ n) (t : K) :
    ∑ x : K, x^3 * tr n (t*x) = 0 := by
  simp only [tr,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have h : 3 + 2^i < Fintype.card K - 1 := by
    have lo : 2^4 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have up : 2^i ≤ (2:ℕ)^(n-1) :=
      Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega)
    rw [hK,show (2:ℕ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega
  simp only [mul_pow,mul_left_comm (b := t ^ 2 ^ i),← pow_add,← mul_sum,
    FiniteField.sum_pow_lt_card_sub_one K _ h,mul_zero]

variable [DecidableEq K] [CharP K 2]

lemma reciprocal_moment (hn : n ≠ 0) : ∑ x : K, x⁻¹ * tr n x = 1 := by
  simp only [tr,mul_sum]
  rw [sum_comm,sum_eq_single 0]
  · simp only [pow_zero,pow_one]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0:K)), inv_zero,zero_mul,zero_add]
    have point (x : K) (hx : x ∈ univ.erase (0:K)) : x⁻¹ * x = 1 :=
      inv_mul_cancel₀ (ne_of_mem_erase hx)
    rw [sum_congr rfl point,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
      mul_one,Nat.cast_sub Fintype.card_pos,FiniteField.cast_card_eq_zero,Nat.cast_one,zero_sub,
      CharTwo.neg_eq]
  · intro i hi hi'
    have gt : 1 < (2:ℕ)^i := one_lt_pow₀ (by decide) hi'
    have lt : 2^i < Fintype.card K := by
      rw [hK]; exact Nat.pow_lt_pow_right (by decide) (mem_range.mp hi)
    have point (x : K) : x⁻¹ * x ^ 2 ^ i = x ^ (2^i - 1) := by
      by_cases hx : x = 0
      · simp [hx,zero_pow (by omega : 2^i - 1 ≠ 0)]
      calc
        _ = x⁻¹ * (x * x^(2^i-1)) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
        _ = _ := inv_mul_cancel_left₀ hx _
    simp_rw [point]
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by omega)
  · simp [hn]

/-- Cubing permutes the summation variable at odd widths. -/
lemma inverse_cube_moment (hn : Odd n) :
    ∑ x : K, x^3 * tr n (x^3)⁻¹ = 1 := by
  let P := goldPerm hK hn (Nat.gcd_one_left n)
  have h : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  have eq := (Equiv.sum_comp (P.trans (Equiv.inv K)) (fun y => y⁻¹ * tr n y)).trans
    (reciprocal_moment hK h)
  simpa [P,goldPerm,gold] using eq

variable [Module (ZMod 2) K]

/-- At odd widths at least five, inverse cubing has a derivative image that is not affine. -/
theorem inverse_cube_not_crooked (hn : Odd n) (large : 5 ≤ n) :
    ¬ Crooked (goldPerm hK hn (Nat.gcd_one_left n)).symm := by
  intro crooked
  obtain ⟨φ,hφ⟩ := crooked 1 one_ne_zero
  obtain ⟨t,rfl⟩ := (Fast.traceDual hK (by omega)).surjective φ
  have eq (x : K) : tr n (x^3)⁻¹ = tr n (t*x) := by
    by_cases hx : x = 0
    · simp [hx,tr_zero]
    have p := hφ x
    rw [inverse_support,Fast.traceDual_apply] at p
    change (∃ u, gold 1 (u+x) - gold 1 u = 1) ↔ _ at p
    rw [exists_diff_iff hK hn (Nat.gcd_one_left n) hx,one_mul] at p
    change tr n (x^3)⁻¹ = 1 ↔ trForm hK 1 (t*x) = 1 at p
    rcases tr_eq_zero_or_one hK (x^3)⁻¹ with h|h <;>
      rcases tr_eq_zero_or_one hK (t*x) with u|u <;> simp [trForm,h,u] at p ⊢
  have m := inverse_cube_moment hK hn
  simp_rw [eq] at m
  rw [linear_moment hK large] at m
  exact zero_ne_one m

/-- An infinite family witnessing strict containment, with no native computation. -/
theorem inverse_cube (hn : Odd n) (large : 5 ≤ n) :
    let P := (goldPerm hK hn (Nat.gcd_one_left n)).symm
    Star P ∧ ¬ Crooked P := by
  have size : 2 ≤ Fintype.card K := by
    rw [hK]
    exact Nat.one_lt_two_pow (by omega)
  exact ⟨Star.symm _ (star hK hn (Nat.gcd_one_left n)) size,
    inverse_cube_not_crooked hK hn large⟩

end KeyAlternating.Gold
