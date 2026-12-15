import KeyAlternating.TagNorm
import KeyAlternating.Tracking

/-!
# The small term in the column update

Each data entry occurs at most twice in one column.
The centered tag block therefore gives a small map from the data to the column.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I)
local notation "r" => (Fintype.card K : ℝ)

abbrev DataSpace (K I : Type*) [Fintype K] := ArraySpace K I × ArraySpace K I

/-- The part of the input to the exceptional column that depends on the two data arrays. -/
noncomputable def columnData (x : DataSpace K I) (b : I) (j : K) : ℝ :=
  let z := dropBit ℓ e j
  let c := b + ℓ j • bit
  if z = 0 then 0 else x.1 c z + x.2 c z

/-- Both copies of each entry give a bounded map in the channel norms. -/
lemma columnData_energy (he : ℓ e = 1) (x : DataSpace K I) (b : I) :
    ∑ j, columnData ℓ e bit x b j ^ 2 ≤ 8 * ‖x‖^2 := by
  let a := fun c z => if z = 0 then (0:ℝ) else x.1 c z + x.2 c z
  have bound (c : I) : ∑ z ∈ univ.filter (fun z => ℓ z = ℓ 0), a c z ^ 2 ≤ 4 * ‖x‖^2 := by
    have p (z : K) : a c z ^ 2 ≤ 2 * (x.1 c z ^ 2 + x.2 c z ^ 2) := by
      unfold a
      split_ifs
      · simp; positivity
      · nlinarith [sq_nonneg (x.1 c z - x.2 c z)]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      ((sum_le_sum (fun z _ => p z)).trans ?_)
    rw [← mul_sum, sum_add_distrib]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x.1 c).trans
      (show ‖x.1‖ ≤ ‖x‖ by rw [Prod.norm_def]; exact le_max_left _ _)) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x.2 c).trans
      (show ‖x.2‖ ≤ ‖x‖ by rw [Prod.norm_def]; exact le_max_right _ _)) 2
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h₁ h₂
    linarith
  rw [pair_sum ℓ e he 0]
  have pair (z : K) (hz : ℓ z = ℓ 0) :
      columnData ℓ e bit x b (dropBit ℓ e z) ^ 2 +
      columnData ℓ e bit x b (dropBit ℓ e z + e) ^ 2 = a b z ^ 2 + a (b+bit) z ^ 2 := by
    simp [columnData, dropBit, hz, he, add_assoc, two_add_self, a]
  rw [sum_congr rfl (fun z hz => pair z (mem_filter.mp hz).2), sum_add_distrib]
  linarith [bound b, bound (b+bit)]

/-- The column data on a state agree with the two terms in the recurrence divided by `s`. -/
lemma columnData_state (v : State K I) (s : ℝ) (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (b : I) (j : K) :
    columnData ℓ e bit (v.data s) b j =
      (v.p (dropBit ℓ e j) (b+ℓ j • bit) + v.q (dropBit ℓ e j) (b+ℓ j • bit)) / s := by
  by_cases hz : dropBit ℓ e j = 0 <;> simp [columnData, hz, hp, hq, State.data, arrayCoord, add_div]

/-- The remainder in the column equation uses the full centered block in each channel. -/
noncomputable def remainder (x : DataSpace K I) : ArraySpace K I :=
  fun b => WithLp.toLp 2 (residual hK d F g b (columnData ℓ e bit x b))

include hn in
/-- A uniform bound on the number of changes gives the remainder estimate in the recurrence. -/
theorem remainder_bound (he : ℓ e = 1) (S : Finset K) {a γ : K} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (same : ∀ b x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x = cubic hK γ x))
    {s L : ℝ} (hs : 0 < s) (hsq : s^2 = r) (hS : (#S : ℝ) ≤ L*s)
    (x : DataSpace K I) :
    ‖remainder hK d F g ℓ e bit x‖ ≤ Real.sqrt (8*(61+32*L^2)) * (1/s * ‖x‖) := by
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  have hr' : 0 < r := by positivity
  have hS' : (#S : ℝ)^2 ≤ L^2*r := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hS 2
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, hsq]
  simp only [remainder, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have h₀ : b = 0 → columnData ℓ e bit x b 0 = 0 := fun _ => by simp [columnData, dropBit]
  refine (tag_norm hK hn d F g b S ha hγ (same b) _ h₀).trans ?_
  have hc : 1+(2*(30*r)+32*(#S : ℝ)^2) ≤ (61+32*L^2)*r := by linarith
  refine (mul_le_mul (div_le_div_of_nonneg_right hc (by positivity))
    (columnData_energy ℓ e bit he x b) (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end KeyAlternating.Fast
