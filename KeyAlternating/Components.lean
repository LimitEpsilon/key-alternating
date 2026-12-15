import KeyAlternating.Parity

/-!
# Bounds on the component maps

A common bound on the number of changed sites controls all four array maps and the tests.
Only the leading coordinates require estimates at individual masks.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    {Z : Type*} [NormedAddCommGroup Z]

/-- The entries used from the leading coordinates have norm at most the maximum coordinate.
The origin of the exceptional column is zero. -/
structure Reads (decode : Z → Input I) : Prop where
  origin : ∀ z, (decode z).H 0 = 0
  mean : ∀ z, |(decode z).p| ≤ ‖z‖
  height : ∀ z b, |(decode z).H b| ≤ ‖z‖
  other : ∀ z b, |(decode z).T b| ≤ ‖z‖
  sign : ∀ z b, |(decode z).M b| ≤ ‖z‖

lemma even_reads : Reads (I := I) evenInput := by
  constructor
  · intro z; rfl
  · intro z; exact norm_le_pi_norm z 0
  · intro z b; simp [evenInput]
  · intro z b; exact norm_le_pi_norm z 1
  · intro z b; simp [evenInput]

lemma odd_reads : Reads (I := I) oddInput := by
  constructor
  · intro z; simp [oddInput]
  · intro z; exact norm_le_pi_norm z 0
  · intro z b
    simp only [oddInput]
    split_ifs
    · rw [abs_zero]; exact norm_nonneg _
    exact norm_le_pi_norm z 2
  · intro z b
    simp only [oddInput]
    split_ifs
    · exact norm_le_pi_norm z 1
    exact norm_le_pi_norm z 3
  · intro z b
    simp only [oddInput]
    split_ifs
    · exact norm_le_pi_norm z 5
    rw [abs_neg]
    exact norm_le_pi_norm z 5

lemma leading_lipschitz_even (x y : Fin 2 → ℝ) : ‖evenMap x - evenMap y‖ ≤ 4*‖x-y‖ := by
  have h (i : Fin 2) : |x i - y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i <;> norm_num [evenMap, abs_le] <;>
    constructor <;> linarith [(abs_le.mp (h 0)).1,(abs_le.mp (h 0)).2,
      (abs_le.mp (h 1)).1,(abs_le.mp (h 1)).2]

lemma leading_lipschitz_odd (x y : Fin 6 → ℝ) : ‖oddMap x - oddMap y‖ ≤ 4*‖x-y‖ := by
  have h (i : Fin 6) : -‖x-y‖ ≤ x i - y i ∧ x i - y i ≤ ‖x-y‖ :=
    abs_le.mp (norm_le_pi_norm (x-y) i)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i <;> norm_num [oddMap, abs_le] <;>
    constructor <;> linarith [h 0,h 1,h 2,h 3,h 4,h 5]

/-- The constant does not depend on the dimension.
Here `L` bounds the number of changes divided by the square root of the word count. -/
noncomputable def componentConstant (L B : ℝ) :=
  20 + 2*B + Real.sqrt (8*(61+32*L^2)) + 5*Real.sqrt (6*(61+32*L^2)+2)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (s : ℝ) (C : Channels K I)
    (main : Z → Z) (decode : Z → Input I) (encode : Output I → Z)
local notation "r" => (Fintype.card K : ℝ)
local notation "U" => system hK d F g ℓ e bit s C main decode encode

lemma first_bound (h : Reads decode) (w : Z × (TestIndex I → ℝ)) (b : I) :
    |(decode w.1).first w.2 b| ≤ 5*‖w‖ := by
  have z : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have y (i : TestIndex I) : |w.2 i| ≤ ‖w‖ :=
    (norm_le_pi_norm w.2 i).trans (by rw [Prod.norm_def]; exact le_max_right _ _)
  unfold Input.first
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((h.mean _).trans z) (y _))) (y _))) ((h.height _ _).trans z)))
      ((h.other _ _).trans z)).trans (le_of_eq (by ring)))

include hn in
/-- The leading error and the number of changes suffice for all the component bounds. -/
theorem system_components (he : ℓ e = 1) (hs : 1 ≤ s) (hsq : s^2 = r)
    (h : Reads decode) (h0 : main 0 = 0)
    (lip : ∀ x y, ‖main x - main y‖ ≤ 4*‖x-y‖)
    (S : Finset K) {a γ : K} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (same : ∀ b x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x = cubic hK γ x))
    {L B D : ℝ} (hS : (#S : ℝ) ≤ L*s) (hb : 0 ≤ B) (hd : componentConstant L B ≤ D)
    (perturb : ∀ w, ‖(U).next w - main w.1‖ ≤ B * (1/s * ‖w‖ + ‖w.2‖)) :
    (U).Components D (1/s) := by
  have hs' : 0 < s := by linarith
  have hδ : 1/s ≤ 1 := by rw [div_le_iff₀ hs']; simpa
  have h₁ := Real.sqrt_nonneg (8*(61+32*L^2))
  have h₂ := Real.sqrt_nonneg (6*(61+32*L^2)+2)
  unfold componentConstant at hd
  have hD : 20 ≤ D := by linarith
  have small (x : DataSpace K I) : ‖remainder hK d F g ℓ e bit x‖ ≤ D*(1/s*‖x‖) :=
    (remainder_bound hK hn d F g ℓ e bit he S ha hγ same hs' hsq hS x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have phase := fun i b => (C.signs i b).2.2
  refine ⟨by linarith, by positivity, hδ, fun x y => (lip x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), ?_, ?_,
    tests_bound hK d F g ℓ e bit C.χ s hs' hsq (fun i => (C.signs i 0).1) (by linarith) small,
    ?_, fun a => (transfer_bound ℓ e bit C.B C.phase phase a).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), ?_, small⟩
  · intro w
    have hz : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hy : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have ml : ‖main w.1‖ ≤ 4*‖w.1‖ := by simpa [h0] using lip w.1 0
    have b := (perturb w).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg w) hδ) hy) hb)
    refine (norm_le_norm_sub_add _ (main w.1)).trans ((add_le_add b ml).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right (show 2*B+4 ≤ D by linarith) (norm_nonneg w)]
  · intro w
    exact (perturb w).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro w
    have hz : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have y (i : TestIndex I) : |w.2 i| ≤ ‖w‖ :=
      (norm_le_pi_norm w.2 i).trans (by rw [Prod.norm_def]; exact le_max_right _ _)
    have y' (i : TestIndex I) : |w.2 i| ≤ 5*‖w‖ := (y i).trans (by linarith [norm_nonneg w])
    have hξ (i : K) : |C.ξ i| ≤ 1 :=
      le_of_sq_le_sq (by rw [sq_abs, (C.signs i 0).2.1, one_pow]) zero_le_one
    refine (mainData_bound ℓ C.B C.phase C.ξ s _ _ _ _ _ hsq phase hξ (by positivity)
      (first_bound decode h w) ?_).trans ?_
    · intro t
      refine ⟨?_, y' _, y' _, y' _⟩
      exact (abs_add_le _ _).trans ((add_le_add ((h.mean _).trans hz) (y _)).trans
        (by linarith [norm_nonneg w]))
    · nlinarith [mul_le_mul_of_nonneg_right hD (norm_nonneg w)]
  · intro w
    have hz : ‖w.1‖ ≤ 5*‖w‖ := (show ‖w.1‖ ≤ ‖w‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans
      (by linarith [norm_nonneg w])
    refine (mainColumn_bound hK hn d F g ℓ e s _ _ _ _ hsq S ha hγ same hS
      (by positivity) (h.origin w.1) (fun b => ⟨first_bound decode h w b, (h.sign _ b).trans hz,
        (h.height _ b).trans hz, (h.other _ b).trans hz⟩)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)

end KeyAlternating.Fast
