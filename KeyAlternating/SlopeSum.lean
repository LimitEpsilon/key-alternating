import KeyAlternating.Basic

/-!
# Slopes of an odd power at one

The geometric sum extends the slope to the missing input 1. Its sum over
the whole field vanishes, while its value at 1 is the exponent modulo two.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K]

/-- The elements of a finite field of order greater than two sum to zero. -/
lemma sum_field (hK : 2 < Fintype.card K) : ∑ x : K, x = 0 := by
  simpa only [pow_one] using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)

variable [DecidableEq K] [CharP K 2]

/-- The slopes from 1 for an odd power of degree below the group order sum to one. -/
theorem slope_sum {d : ℕ} (hd : Odd d) (hlt : d < Fintype.card K - 1) :
    ∑ x ∈ univ.erase (1 : K), (x^d - 1) / (x - 1) = 1 := by
  have geom (x : K) (hx : x ∈ univ.erase (1 : K)) :
      (x^d - 1) / (x - 1) = ∑ i ∈ range d, x^i :=
    (geom_sum_eq (ne_of_mem_erase hx) d).symm
  have total : ∑ x : K, ∑ i ∈ range d, x^i = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun i hi =>
      FiniteField.sum_pow_lt_card_sub_one K i ((mem_range.mp hi).trans hlt)
  rw [sum_congr rfl geom, sum_erase_eq_sub (mem_univ _), total, zero_sub, CharTwo.neg_eq]
  obtain ⟨k, rfl⟩ := hd
  simp [CharTwo.two_eq_zero]

end KeyAlternating.Homogeneous
