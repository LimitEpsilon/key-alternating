import KeyAlternating.InverseUpper

/-!
# The signed difference table of inversion

For a cubic sign, the ordinary solutions for a pair of nonzero differences have equal weights.
The two inputs at the poles give a separate term.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)

/-- The signed count at one entry of the difference table. -/
noncomputable def signedCount (F : Equiv.Perm K) (τ : K → ℝ) (i j : K) :=
  ∑ x ∈ univ.filter (fun x => F (x+i) - F x = j), τ x * τ (x+i)

/-- The sign of the alternating channel before changing the permutation. -/
noncomputable def cubic (γ x : K) : ℝ := Even.psi hK (γ*x^3)

lemma cubic_product (γ x i : K) :
    cubic hK γ x * cubic hK γ (x+i) =
      cubic hK γ i * Even.psi hK (γ*i*(x*(x+i))) := by
  have eq : γ*x^3 + γ*(x+i)^3 = γ*i^3 + γ*i*(x*(x+i)) := by
    have h : (x+i)^2 = x^2+i^2 := by rw [add_sq, CharTwo.two_eq_zero (R := K)]; ring
    rw [pow_succ (x+i) 2, h]
    linear_combination (γ * x^3) * (CharTwo.two_eq_zero (R := K))
  unfold cubic
  rw [← Int.cast_mul, ← Int.cast_mul, ← Even.psi_add, ← Even.psi_add, eq]

lemma inv_pair {i j x : K} (hj : j ≠ 0) (hx : x ≠ 0) (hxi : x ≠ i)
    (eq : (x+i)⁻¹ - x⁻¹ = j) : x*(x+i) = i*j⁻¹ := by
  have h : x+i ≠ 0 := by rw [← two_sub_eq_add, sub_ne_zero]; exact hxi
  rw [← div_eq_mul_inv, eq_div_iff hj, ← eq]
  field_simp
  linear_combination -(CharTwo.two_eq_zero (R := K))*i

include hn in
/-- Two character rows and the exceptional pair give the full signed count. -/
theorem signed_inverse (γ : K) {i j : K} (hi : i ≠ 0) (hj : j ≠ 0) :
    signedCount (Even.invPerm K) (cubic hK γ) i j =
      cubic hK γ i * ((Even.psi hK (γ*i^2*j⁻¹) : ℝ) +
        Even.psi hK ((γ*i^2+i⁻¹)*j⁻¹) + 2 * (if i = j⁻¹ then 1 else 0)) := by
  let E := univ.filter (fun x => Even.invPerm K (x+i) - Even.invPerm K x = j)
  let w : ℝ := Even.psi hK (γ*i^2*j⁻¹)
  let u := cubic hK γ i
  have h0 : (0:K) ∈ E ↔ i = j⁻¹ := by simp [E, Even.invPerm, inv_eq_iff_eq_inv]
  have h1 : i ∈ E ↔ i = j⁻¹ := by
    simp [E, Even.invPerm, CharTwo.add_self_eq_zero, CharTwo.neg_eq, inv_eq_iff_eq_inv]
  have hc : cubic hK γ 0 = 1 := by simp [cubic, Even.psi, chi]
  have term (x : K) (hx : x ∈ E) :
      cubic hK γ x * cubic hK γ (x+i) =
        u*w + (if x = 0 then u-u*w else 0) + (if x = i then u-u*w else 0) := by
    by_cases h : x = 0
    · simp [h, hc, Ne.symm hi, u]
    by_cases h' : x = i
    · simp [h', hi, CharTwo.add_self_eq_zero, hc, u]
    have he : (x+i)⁻¹ - x⁻¹ = j := (mem_filter.mp hx).2
    rw [cubic_product, inv_pair hj h h' he, ite_eq_right h, ite_eq_right h', add_zero,
      add_zero, show γ*i*(i*j⁻¹) = γ*i^2*j⁻¹ by ring]
  change ∑ x ∈ E, _ = _
  rw [sum_congr rfl term]
  have card : (#E : ℝ) = 2 * (if i = j⁻¹ then 1 else 0) + 1 + Even.psi hK (i⁻¹*j⁻¹) :=
    Even.ddt_inv_psi hK hn hi hj
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card, sum_ite_eq', h0, h1,
    add_mul (γ*i^2), Even.psi_add, Int.cast_mul, u, w]
  split_ifs <;> ring

end KeyAlternating.Fast
