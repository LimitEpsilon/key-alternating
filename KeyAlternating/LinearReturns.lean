import KeyAlternating.PairingRows

/-!
# Averaging the two data maps

The linear map on the word permutes the nonzero entries.
The offset multiplies only the second data array by a sign.
The two maps before this change of coordinates may be arbitrary bounded additive maps.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I J W : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype W]
    [DecidableEq J] [DecidableEq W]
local notation "r" => (Fintype.card K : ℝ)
local notation "E" => (univ.erase (0 : K))

/-- The dependence of the two data arrays on the word permutation and the offset. -/
noncomputable def move (k : K) (B : K ≃+ K) (x : DataSpace K I) : DataSpace K I :=
  (fun b => WithLp.toLp 2 fun z => if z = 0 then 0 else x.1 b (B z),
   fun b => WithLp.toLp 2 fun z => if z = 0 then 0 else x.2 b (B z) * Even.psi hK (B z*k))

lemma slice_move (k : K) (B : K ≃+ K) (x : DataSpace K I) (q : Bool) (b : I) (z : K) :
    slice (move hK k B x) q b z = if z = 0 then 0 else column hK q (slice x q b) k (B z) := by
  cases q <;> rfl

variable (Y : DataSpace K I →+ (J → ℝ))
    (H : Bool → ((W → ℝ) × (J → ℝ) →+ DataSpace K I))
    {s D : ℝ} (k : K) (B : K ≃+ K)

/-- The normalized column of a data map on one basis vector. -/
noncomputable def mapColumn (s : ℝ) (t : Bool) (a : Bool × I × (W ⊕ J)) (z : K) :=
  s * slice (H t (unitCoord a.2.2)) a.1 a.2.1 z

lemma apply_moved (hy : Continuous Y) (x : DataSpace K I) (j : J) :
    Y (move hK k B x) j = ∑ q, ∑ b, ∑ z ∈ E,
      testRow Y j q b z * column hK q (slice x q b) k (B z) := by
  generalize eq : move hK k B x = u
  have p (q : Bool) (b : I) :
      Y (insertWord q b (slice u q b)) j = ∑ z ∈ E,
        testRow Y j q b z * column hK q (slice x q b) k (B z) := by
    rw [test_apply Y hy _ _ _ _ (by rw [← eq, slice_move, ite_eq_left rfl])]
    apply sum_congr rfl
    intro z hz
    rw [← eq, slice_move, ite_eq_right (ne_of_mem_erase hz)]
  conv_lhs => rw [← slices_expand u]
  simp only [map_sum]
  simp [p]

lemma apply_column (hs : s^2 = r) (hy : Continuous Y) (t : Bool)
    (j : J) (i : W ⊕ J) :
    Y (move hK k B (H t (unitCoord i))) j = ∑ q, ∑ b,
      (∑ z ∈ E, s * testRow Y j q b z * column hK q (mapColumn H s t (q,b,i)) k (B z)) / r := by
  have hr : 0 < r := by positivity
  rw [apply_moved hK Y k B hy]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro b _
  rw [eq_div_iff hr.ne', sum_mul]
  apply sum_congr rfl
  intro z _
  cases q <;> simp [mapColumn, column, ← hs] <;> ring

/-- Expansion in the basis of the leading coordinates and the tests gives the return sum. -/
theorem apply_return (hs : s^2 = r) (hy : Continuous Y) (t : Bool) (hc : Continuous (H t))
    (w : (W → ℝ) × (J → ℝ)) :
    Y (move hK k B (H t w)) =
      returnSum hK (fun j q b z => s * testRow Y j q b z) (mapColumn H s) k B t w := by
  have exp : move hK k B (H t w) = ∑ i, coordinate w i • move hK k B (H t (unitCoord i)) := by
    have eh : H t w = ∑ i, coordinate w i • H t (unitCoord i) := by
      conv_lhs => rw [← unit_expand w]
      simp only [map_sum, map_real_smul (H t) hc]
    rw [eh]
    ext b z <;> by_cases hz : z = 0 <;>
      simp [move, hz, Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum, add_mul, sum_mul, mul_assoc]
  funext j
  rw [exp, map_sum]
  simp only [map_real_smul Y hy, returnSum, Fintype.sum_prod_type]
  have eval (f : W ⊕ J → J → ℝ) : (∑ i, f i) j = ∑ i, f i j := by simp
  rw [eval]
  simp only [Pi.smul_apply, smul_eq_mul, apply_column hK Y H k B hs hy, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- One permutation and offset make both returns small.
The means only require tests on arrays that are constant away from the origin. -/
theorem choose_linear (hn : 2 ≤ n) (hs : 0 < s) (hsq : s^2 = r)
    (hy : ∀ x, ‖Y x‖ ≤ D*‖x‖) (hh : ∀ t x, ‖H t x‖ ≤ D*‖x‖)
    (hm : ∀ b, ‖Y (insertWord false b (fun z => if z = 0 then 0 else 1))‖ ≤ D) :
    ∃ (k : K) (B : K ≃+ K), UsesDataMap B ∧ ∀ t w, ‖Y (move hK k B (H t w))‖ ≤
      returnConstant W J I (D^2) * (1/s * ‖w‖) := by
  have cy := AddMonoidHomClass.continuous_of_bound Y D hy
  have ch (t : Bool) := AddMonoidHomClass.continuous_of_bound (H t) D (hh t)
  have row (j : J) (q : Bool) (b : I) :
      ∑ z ∈ E, (s * testRow Y j q b z)^2 ≤ r*D^2 := by
    simp only [mul_pow, hsq, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (testRow_energy Y hy j q b) (by positivity)
  have col (t : Bool) (i : Bool × I × (W ⊕ J)) :
      ∑ z, mapColumn H s t i z ^ 2 ≤ r*D^2 := by
    simp only [mapColumn, mul_pow, hsq, ← mul_sum]
    have h : ‖H t (unitCoord i.2.2)‖ ≤ D := by simpa [unit_norm] using hh t (unitCoord i.2.2)
    exact mul_le_mul_of_nonneg_left ((slice_energy _ _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) h 2)) (by positivity)
  have mean (j : J) (b : I) :
      (∑ z ∈ E, s * testRow Y j false b z)^2 ≤ r*D^2 := by
    rw [← mul_sum, mul_pow, hsq, testRow_sum Y cy]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (by positivity)
    exact (norm_le_pi_norm _ j).trans ((hm b).trans (le_abs_self D))
  obtain ⟨a,B',hB,u⟩ := choose_returns hK _ _ hn hs hsq (sq_nonneg D) row col mean
  refine ⟨a,B',hB,fun t w => ?_⟩
  rw [apply_return hK Y H a B' hsq cy t (ch t)]
  exact u t w

end KeyAlternating.Fast
