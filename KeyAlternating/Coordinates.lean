import KeyAlternating.InverseUpper
import KeyAlternating.Returns
import KeyAlternating.TrackingBound

/-!
# The statistical distance in Walsh coordinates

Orthogonality gives a bound on the statistical distance from the sum of squared character averages.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
local notation "N" => (Fintype.card V : ℝ)
local notation "Dual" => Module.Dual (ZMod 2) V
variable (d : V ≃ Module.Dual (ZMod 2) V)

/-- The unnormalized Walsh transform in the order of the masks given by `d`. -/
noncomputable def transform (p : V → ℝ) (i : V) : ℝ :=
  ∑ a, p a * chi (d i a)

/-- The Walsh characters for distinct differences are orthogonal. -/
lemma orthogonal (a b : V) :
    ∑ i, (chi (d i a) : ℝ) * chi (d i b) = if a = b then N else 0 := by
  let : Fintype Dual := Fintype.ofFinite _
  have card : Fintype.card Dual = Fintype.card V := (Fintype.card_congr d).symm
  have h := sum_dual_chi (a+b)
  rw [← d.sum_comp (fun u : Dual => chi (u (a+b))), card] at h
  have eq : a+b = 0 ↔ a = b := by rw [← two_sub_eq_add, sub_eq_zero]
  simp only [map_add, chi_add, eq] at h
  exact_mod_cast h

/-- Walsh inversion for real errors. -/
lemma invert (p : V → ℝ) (a : V) :
    ∑ i, transform d p i * chi (d i a) = N * p a := by
  simp only [transform, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, orthogonal, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The sum of the Walsh squares is the group size times the squared two-norm. -/
lemma energy (p : V → ℝ) : ∑ i, transform d p i ^ 2 = N * ∑ b, p b ^ 2 := by
  have e (i : V) : transform d p i ^ 2 =
      ∑ b, p b * (transform d p i * chi (d i b)) := by
    rw [sq, transform, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [sum_comm]
  simp only [← mul_sum, invert, sq, mul_left_comm (p _) N]

/-- The scaled error from the input difference `a` after `k` steps. -/
noncomputable def error (P : Equiv.Perm V) (r : ℝ) (a : V) (k : ℕ) (i : V) : ℝ :=
  r^k * transform d (fun b => diffLaw P k a b - unifNZ V b) i

/-- The Euclidean norm of the error in Walsh coordinates bounds the statistical distance. -/
theorem error_tv (P : Equiv.Perm V) {r : ℝ} (hr : 0 < r) (a : V) (k : ℕ)
    {u : ℝ} (hu : 0 ≤ u) (he : ∑ i, error d P r a k i ^ 2 ≤ (2*u)^2) :
    tv (diffLaw P k a) (unifNZ V) * r^k ≤ u := by
  let p := fun b => diffLaw P k a b - unifNZ V b
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) (fun b => |p b|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  simp only [error, mul_pow, ← mul_sum, energy] at he
  have e : (r^k * ∑ b, |p b|)^2 ≤ (2*u)^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by rw [mul_pow 2]; exact he)
  have := le_of_sq_le_sq e (by positivity)
  change 1 / 2 * (∑ b, |p b|) * r ^ k ≤ u
  linarith

/-- A point mass minus the uniform difference distribution gives bounded Walsh coordinates. -/
lemma initial_error (P : Equiv.Perm V) (r : ℝ) {a : V} (ha : a ≠ 0) (i : V) :
    |error d P r a 0 i| ≤ 2 := by
  have hN : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
  rw [error, pow_zero, one_mul, transform]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e (b : V) : |(chi (d i b) : ℝ)| = 1 := by simp [chi]; split_ifs <;> norm_num
  have bound (b : V) : |(diffLaw P 0 a b - unifNZ V b) * (chi (d i b) : ℝ)| ≤
      diffLaw P 0 a b + unifNZ V b := by
    rw [abs_mul, e, mul_one]
    have hu : 0 ≤ unifNZ V b := by
      have : 0 < N - 1 := by linarith
      unfold unifNZ
      split_ifs <;> positivity
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (diffLaw_nonneg P 0 a b), abs_of_nonneg hu])
  refine (sum_le_sum (fun b _ => bound b)).trans ?_
  rw [sum_add_distrib, sum_diffLaw, sum_uniform hN]
  norm_num

end KeyAlternating.Fast
