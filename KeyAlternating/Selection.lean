import KeyAlternating.Returns
import KeyAlternating.Averaging

/-!
# A common choice for both returns

Each entry in a return matrix is a sum over the bit channels and the two data arrays.
Bounding every summand gives an operator bound in the maximum norm on the tests.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
  {n : ℕ} (hK : Fintype.card K = 2^n)
  {W J I : Type*} [Fintype W] [Fintype J] [Fintype I]
  {X H : Type*} [NormedAddCommGroup X] [NormedAddCommGroup H]
local notation "r" => (Fintype.card K : ℝ)
local notation "E" => (univ.erase (0 : K))

/-- The selected entry of the vector of leading coordinates and tests. -/
def coordinate (w : (W → ℝ) × (J → ℝ)) (i : W ⊕ J) := Sum.elim w.1 w.2 i

lemma coordinate_bound (w : (W → ℝ) × (J → ℝ)) (i : W ⊕ J) : |coordinate w i| ≤ ‖w‖ := by
  rw [Prod.norm_def]
  cases i with
  | inl a => exact (norm_le_pi_norm w.1 a).trans (le_max_left _ _)
  | inr a => exact (norm_le_pi_norm w.2 a).trans (le_max_right _ _)

variable (y : J → Bool → I → K → ℝ) (f : Bool → (Bool × I × (W ⊕ J)) → K → ℝ)

/-- The test indexed by `j` applied to the data or to the data from the exceptional column.
The first bit in the index of `f` selects the return. -/
noncomputable def returnSum (k : K) (B : K ≃+ K) (t : Bool)
    (w : (W → ℝ) × (J → ℝ)) (j : J) :=
  ∑ i : (Bool × I × (W ⊕ J)), ((∑ z ∈ E, y j i.1 i.2.1 z * column hK i.1 (f t i) k (B z)) / r) *
    coordinate w i.2.2

/-- A bound independent of the field size for the two operator norms after scaling by `s`. -/
noncomputable def returnConstant (W J I : Type*) [Fintype W] [Fintype J] [Fintype I] (C : ℝ) :=
  (Fintype.card (Bool × I × (W ⊕ J)) : ℝ) *
    Real.sqrt (8 * Fintype.card (Bool × J × Bool × I × (W ⊕ J)) * C^2)

variable {s C : ℝ}

/-- One linear map and one offset work on the whole space for both returns. -/
theorem choose_returns (hn : 2 ≤ n) (hs : 0 < s) (hsq : s^2 = r) (hc : 0 ≤ C)
    (hy : ∀ j q b, ∑ z ∈ E, y j q b z ^ 2 ≤ r*C)
    (hf : ∀ t i, ∑ z, f t i z ^ 2 ≤ r*C)
    (hm : ∀ j b, (∑ z ∈ E, y j false b z)^2 ≤ r*C) :
    ∃ (k : K) (B : K ≃+ K), UsesDataMap B ∧ ∀ t w,
      ‖returnSum hK y f k B t w‖ ≤ returnConstant W J I C * (1/s * ‖w‖) := by
  obtain ⟨k,B,hB,p⟩ := small_pairings hK hn (fun i : (Bool × J × (Bool × I × (W ⊕ J))) => i.2.2.1)
    (fun i => y i.2.1 i.2.2.1 i.2.2.2.1) (fun i => f i.1 i.2.2) hc
    (fun _ => hy _ _ _) (fun _ => hf _ _) (fun i h => by rw [h]; exact hm _ _)
  let A : ℝ := Real.sqrt (8 * Fintype.card (Bool × J × (Bool × I × (W ⊕ J))) * C^2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨k,B,hB,fun t w => (pi_norm_le_iff_of_nonneg (by unfold returnConstant; positivity)).mpr ?_⟩
  intro j
  have one (i : (Bool × I × (W ⊕ J))) :
      |((∑ z ∈ E, y j i.1 i.2.1 z * column hK i.1 (f t i) k (B z)) / r) *
        coordinate w i.2.2| ≤ A/s * ‖w‖ := by
    rw [abs_mul]
    refine mul_le_mul ?_ (coordinate_bound w _) (abs_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, div_pow A, hsq, show A^2 = 8 * (Fintype.card (Bool × J × (Bool × I × (W ⊕ J))) : ℝ) * C^2 from
      Real.sq_sqrt (by positivity)]
    exact p (t,j,i)
  rw [Real.norm_eq_abs, returnSum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => one i).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  change (Fintype.card (Bool × I × (W ⊕ J)) : ℝ) * (A/s * ‖w‖) ≤ Fintype.card (Bool × I × (W ⊕ J)) * A * (1/s * ‖w‖)
  exact le_of_eq (by ring)

/-- The row and column estimates imply all bounds for some member of the family. -/
theorem choose_bounds (hn : 2 ≤ n) (hs : 0 < s) (hsq : s^2 = r) (hc : 0 ≤ C)
    (hy : ∀ j q b, ∑ z ∈ E, y j q b z ^ 2 ≤ r*C)
    (hf : ∀ t i, ∑ z, f t i z ^ 2 ≤ r*C)
    (hm : ∀ j b, (∑ z ∈ E, y j false b z)^2 ≤ r*C)
    (F : K → (K ≃+ K) → Update (W → ℝ) (J → ℝ) X H)
    {D : ℝ} (hd : returnConstant W J I C ≤ D)
    (h : ∀ k B, (F k B).Components D (1/s))
    (h₁ : ∀ k B w, (F k B).Y ((F k B).Φ w) = returnSum hK y f k B false w)
    (h₂ : ∀ k B w, (F k B).Y ((F k B).L ((F k B).Γ w)) = returnSum hK y f k B true w) :
    ∃ k B, (F k B).Bounds D (1/s) := by
  obtain ⟨k,B,_,p⟩ := choose_returns hK y f hn hs hsq hc hy hf hm
  refine ⟨k,B,h k B,fun w => ?_,fun w => ?_⟩
  · rw [h₁]
    exact (p false w).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  · rw [h₂]
    exact (p true w).trans (mul_le_mul_of_nonneg_right hd (by positivity))

end KeyAlternating.Fast
