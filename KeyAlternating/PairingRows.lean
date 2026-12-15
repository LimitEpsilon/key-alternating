import KeyAlternating.Remainder
import KeyAlternating.Selection

/-!
# The rows and columns for the averaging argument

Each row acts on one array in one bit channel.
Applying the test to its own coefficients bounds the squared norm of this row.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K I J W : Type*} [Fintype K] [DecidableEq K] [Zero K] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype W]
local notation "r" => (Fintype.card K : ℝ)
local notation "E" => (univ.erase (0 : K))

/-- Read one array in a bit channel. -/
noncomputable def slice (x : DataSpace K I) (q : Bool) (b : I) (z : K) :=
  if q then x.2 b z else x.1 b z

/-- Insert one array into a bit channel. -/
noncomputable def insertWord (q : Bool) (b : I) (p : K → ℝ) : DataSpace K I :=
  let w : ArraySpace K I := Pi.single b (WithLp.toLp 2 p)
  if q then (0,w) else (w,0)

lemma word_norm (q : Bool) (b : I) (p : K → ℝ) : ‖insertWord q b p‖^2 = ∑ z, p z ^ 2 := by
  cases q <;> simp [insertWord, Prod.norm_def, Pi.norm_single, EuclideanSpace.norm_sq_eq]

lemma slice_energy (x : DataSpace K I) (q : Bool) (b : I) :
    ∑ z, slice x q b z ^ 2 ≤ ‖x‖^2 := by
  have h (u : ArraySpace K I) (hu : ‖u‖ ≤ ‖x‖) : ∑ z, u b z ^ 2 ≤ ‖x‖^2 := by
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u b).trans hu) 2
  cases q
  · exact h x.1 (by rw [Prod.norm_def]; exact le_max_left _ _)
  · exact h x.2 (by rw [Prod.norm_def]; exact le_max_right _ _)

lemma word_expand (q : Bool) (b : I) (p : K → ℝ) (hp : p 0 = 0) :
    insertWord q b p = ∑ z ∈ E, p z • insertWord q b (Pi.single z 1) := by
  rw [sum_erase_eq_sub (mem_univ _), hp, zero_smul, sub_zero]
  cases q <;> ext c i <;> by_cases h : c = b <;>
    simp [insertWord, Pi.single_apply, h, Prod.fst_sum, Prod.snd_sum,
      WithLp.ofLp_sum, mul_ite, sum_ite_eq]

lemma slices_expand (x : DataSpace K I) :
    ∑ q, ∑ b, insertWord q b (slice x q b) = x := by
  ext c i <;> simp [slice, insertWord, Prod.fst_sum, Prod.snd_sum,
    Pi.single_apply, sum_ite_eq]

variable (Y : DataSpace K I →+ (J → ℝ))

/-- The coefficients of the test, in the order of the unscaled word entries. -/
noncomputable def testRow (j : J) (q : Bool) (b : I) (z : K) :=
  Y (insertWord q b (Pi.single z 1)) j

lemma test_apply (hy : Continuous Y) (j : J) (q : Bool) (b : I) (p : K → ℝ) (hp : p 0 = 0) :
    Y (insertWord q b p) j = ∑ z ∈ E, testRow Y j q b z * p z := by
  rw [word_expand q b p hp, map_sum]
  simp [hp, map_real_smul Y hy, testRow, mul_comm]

/-- The norm bound on the tests bounds each row on the nonzero words. -/
theorem testRow_energy {D : ℝ} (bound : ∀ x, ‖Y x‖ ≤ D*‖x‖)
    (j : J) (q : Bool) (b : I) : ∑ z ∈ E, testRow Y j q b z ^ 2 ≤ D^2 := by
  let p := fun z => if z = 0 then 0 else testRow Y j q b z
  let x := insertWord q b p
  have hx : ‖x‖^2 = ∑ z ∈ E, testRow Y j q b z ^ 2 := by
    rw [word_norm, ← add_sum_erase _ _ (mem_univ 0)]
    simp only [p, ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact sum_congr rfl fun z hz => by rw [ite_eq_right (ne_of_mem_erase hz)]
  have he : Y x j = ‖x‖^2 := by
    rw [hx, test_apply Y (AddMonoidHomClass.continuous_of_bound Y D bound) _ _ _ p (by simp [p])]
    exact sum_congr rfl fun z hz => by simp [p,ne_of_mem_erase hz,sq]
  have h : ‖x‖^2 ≤ D*‖x‖ := he.ge.trans ((le_abs_self _).trans
    ((norm_le_pi_norm (Y x) j).trans (bound x)))
  rw [← hx]
  nlinarith [sq_nonneg (D - ‖x‖)]

/-- The mean condition on a row is a bound on the test of a constant array. -/
lemma testRow_sum (hy : Continuous Y) (j : J) (b : I) :
    ∑ z ∈ E, testRow Y j false b z =
      Y (insertWord false b (fun z => if z = 0 then 0 else 1)) j := by
  rw [test_apply Y hy _ _ _ _ (by simp)]
  exact sum_congr rfl fun z hz => by simp [ne_of_mem_erase hz]

variable [DecidableEq W] [DecidableEq J]

/-- The basis of the leading coordinates and the tests. -/
noncomputable def unitCoord (i : W ⊕ J) : (W → ℝ) × (J → ℝ) :=
  Sum.elim (fun a => (Pi.single a 1,0)) (fun a => (0,Pi.single a 1)) i

lemma unit_norm (i : W ⊕ J) : ‖unitCoord i‖ = 1 := by
  cases i <;> simp [unitCoord, Prod.norm_def, Pi.norm_single]

lemma unit_expand (w : (W → ℝ) × (J → ℝ)) :
    ∑ i, coordinate w i • unitCoord i = w := by
  ext <;> simp [Fintype.sum_sum_type, coordinate, unitCoord, Prod.fst_sum, Prod.snd_sum,
    Pi.single_apply, mul_ite, sum_ite_eq]

end KeyAlternating.Fast
