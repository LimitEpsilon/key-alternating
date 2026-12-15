import KeyAlternating.Multiplier
import KeyAlternating.InverseUpper
import KeyAlternating.EvenDim

/-!
# The difference chain in Walsh coordinates

The square of a Walsh coefficient gives an entry of the kernel in Walsh coordinates.
The repeated multiplier contributes one cross term to the square.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

section Transform
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
local notation "N" => (Fintype.card V : ℝ)

/-- The normalized Walsh square is a sum against the kernel on all differences. -/
theorem walsh_kernel (P : Equiv.Perm V) (u w : Module.Dual (ZMod 2) V) :
    ((walsh P u w : ℝ) / N)^2 =
      (∑ b, (∑ a, (chi (u a) : ℝ) * kernel P a b) * chi (w b)) / N := by
  have h := congrArg (fun y : ℤ => (y : ℝ)) (walsh_sq_eq_dsum P u w)
  simp only [dsum, Int.cast_pow, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  rw [div_pow, h]
  simp only [kernel_eq, ← mul_div_assoc, ← sum_div, div_mul_eq_mul_div, div_div, sq]

end Transform

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
local notation "r" => (Fintype.card K : ℝ)

/-- A nonzero mask makes the nonzero tags select distinct nonzero input masks. -/
lemma mask_equiv (B : K ≃+ K) {a z : K} (ha : a ≠ 0) (hz : z ≠ 0) :
    ∃ e : Equiv.Perm K, e 0 = 0 ∧ e a = B z ∧
      ∀ v, v ≠ 0 → e v = B (multiplier a v * z) := by
  let e := (Equiv.mulRight₀ (z/a) (div_ne_zero hz ha)).trans B.toEquiv
  refine ⟨e, by simp [e], ?_, ?_⟩
  · simp [e, mul_div_cancel₀ _ ha]
  · intro v hv
    simp [e, multiplier, hv, div_mul_eq_mul_div, mul_div_assoc]

/-- The square for a nonzero data mask has one extra diagonal term and one cross term. -/
theorem repeated_square (B : K ≃+ K) {a z : K} (ha : a ≠ 0) (hz : z ≠ 0)
    (sign f : K → ℝ) (hs : ∀ v, sign v ^ 2 = 1) :
    ∑ i, (∑ v, if B (multiplier a v * z) = i then sign v else 0)^2 * f i =
      ∑ i ∈ univ.erase 0, f i + (1 + 2 * sign 0 * sign a) * f (B z) := by
  obtain ⟨e,e0,ea,ev⟩ := mask_equiv B ha hz
  have fiber (i : K) : (∑ v, if B (multiplier a v * z) = e i then sign v else 0) =
      (if a = i then sign 0 else 0) + (if i = 0 then 0 else sign i) := by
    rw [← add_sum_erase _ _ (mem_univ 0)]
    have e' : B (multiplier a 0 * z) = e a := by simp [multiplier, ea]
    simp only [e', e.injective.eq_iff]
    congr 1
    rw [sum_congr (g := fun v => if v = i then sign v else 0) rfl (fun v hv => by simp only [← ev v (ne_of_mem_erase hv), e.injective.eq_iff])]
    simp [sum_ite_eq', ite_not]
  rw [← Equiv.sum_comp e]
  have point (i : K) : (∑ v, if B (multiplier a v * z) = e i then sign v else 0)^2 *
      f (e i) = (if i = 0 then 0 else f (e i)) +
      if a = i then (1 + 2 * sign 0 * sign a) * f (B z) else 0 := by
    rw [fiber]
    by_cases h : a = i
    · subst i
      rw [ite_eq_left rfl, ite_eq_right ha, ea, add_sq, hs, hs, ite_eq_right ha, ite_eq_left rfl]
      ring
    simp only [ite_eq_right h, zero_add, add_zero]
    by_cases hi : i = 0 <;> simp [hi, hs]
  simp_rw [point, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 1
  rw [sum_ite, sum_const_zero, zero_add, filter_ne', sum_erase_eq_sub (mem_univ _),
    sum_erase_eq_sub (mem_univ _), e0, Equiv.sum_comp]

variable [CharP K 2] [Module (ZMod 2) K]

/-- A signed row sum of Walsh squares gives the autocorrelation at the selected difference. -/
theorem autocorrelation {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (e : K) (f : K → ℝ) :
    ∑ j, (∑ x, f x * (Even.psi hK (x*j) : ℝ))^2 * (Even.psi hK (e*j) : ℝ) =
      r * ∑ x, f x * f (x+e) := by
  have cross (x y : K) :
      ∑ j, f x * (Even.psi hK (x*j) : ℝ) * (f y * (Even.psi hK (y*j) : ℝ)) *
        (Even.psi hK (e*j) : ℝ) = if y = x+e then r*f x*f y else 0 := by
    simp_rw [mul_mul_mul_comm (f x) _ (f y), mul_assoc (f x * f y),
      ← Int.cast_mul, ← Even.psi_add, ← add_mul, ← mul_sum, ← Int.cast_sum,
      Even.sum_psi_mul hK hn]
    have he : x+y+e = 0 ↔ y = x+e := by
      rw [add_comm x y, add_assoc, Even.add_eq_zero_iff_eq']
    simp only [he]
    split_ifs <;> push_cast <;> ring
  simp_rw [sq (∑ x, _ * _), sum_mul_sum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [cross, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The Walsh amplitude after the sum over the optional bit.
The sign on a tag includes its output mask, input mask and offset. -/
noncomputable def amplitude {n : ℕ} (hK : Fintype.card K = 2^n)
    (A : K ≃+ K) (a z i : K) (sign : K → ℝ) : ℝ :=
  (∑ v, ∑ x, sign v * Even.psi hK (z * (multiplier a v * A x) + i*x)) / r^2

/-- The sum over the data word forces the input mask for each tag. -/
theorem amplitude_eq {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (A B : K ≃+ K) (adj : ∀ t x, Even.psi hK (t * A x) = Even.psi hK (B t * x))
    (a z i : K) (sign : K → ℝ) :
    amplitude hK A a z i sign =
      (∑ v, if B (multiplier a v * z) = i then sign v else 0) / r := by
  have hr : 0 < r := by positivity
  have inner (v : K) :
      ∑ x, sign v * (Even.psi hK (z * (multiplier a v * A x) + i*x) : ℝ) =
        (if B (multiplier a v * z) = i then sign v else 0) * r := by
    have eq (x : K) : Even.psi hK (z * (multiplier a v * A x) + i*x) =
        Even.psi hK ((B (multiplier a v * z) + i) * x) := by
      rw [← mul_assoc, mul_comm z, add_mul, Even.psi_add, adj, Even.psi_add]
    simp_rw [eq, ← mul_sum, ← Int.cast_sum, Even.sum_psi_mul hK hn,
      Even.add_eq_zero_iff_eq']
    split_ifs <;> simp
  unfold amplitude
  simp_rw [inner, ← sum_mul]
  field_simp
  simp only [mul_comm z]

/-- At a nonzero data mask the repeated multiplier gives the full correction to the row. -/
theorem nonzero_row {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (A B : K ≃+ K) (adj : ∀ t x, Even.psi hK (t * A x) = Even.psi hK (B t * x))
    {a z : K} (ha : a ≠ 0) (hz : z ≠ 0) (sign f : K → ℝ) (hs : ∀ v, sign v ^ 2 = 1) :
    r^2 * ∑ i, amplitude hK A a z i sign ^ 2 * f i =
      ∑ i ∈ univ.erase 0, f i + (1 + 2 * sign 0 * sign a) * f (B z) := by
  have hr : 0 < r := by positivity
  simp_rw [amplitude_eq hK hn A B adj, div_pow, div_mul_eq_mul_div, ← sum_div]
  rw [mul_div_cancel₀ _ (by positivity), repeated_square B ha hz sign f hs]

/-- At the zero data mask only the tag amplitude remains. -/
theorem zero_row {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (A B : K ≃+ K) (adj : ∀ t x, Even.psi hK (t * A x) = Even.psi hK (B t * x))
    (a : K) (sign f : K → ℝ) :
    ∑ i, amplitude hK A a 0 i sign ^ 2 * f i =
      ((∑ v, sign v) / r)^2 * f 0 := by
  rw [sum_eq_single 0]
  · simp [amplitude_eq hK hn A B adj]
  · intro i _ hi
    simp [amplitude_eq hK hn A B adj, Ne.symm hi]
  · simp

end KeyAlternating.Fast
