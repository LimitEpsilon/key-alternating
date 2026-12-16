import KeyAlternating.Directions
import KeyAlternating.ChooseCoefficient

/-!
# The first four returns to the vertical direction

The mean-zero condition leaves just the term at the horizontal direction
in the first application of the perturbation. Reindexing the next sum by
y ↦ κ/y gives the two correlation sums and the score used to choose κ.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : K → ℝ) (hz : H 0 = 0) (mean : ∑ x, H x = 0) {κ : K} (hκ : κ ≠ 0)
local notation "q" => (Fintype.card K : ℝ)
local notation "E" => (perturb H κ)

omit [DecidableEq K] in
lemma return_zero : spike (some (0:K)) = -1 := rfl

include mean

/-- The first perturbed vector at any finite direction. -/
lemma perturb_spike (κ u : K) :
    perturb H κ spike (some u) = 2/q * ((q+1)*H u) := by
  have shift : ∑ z, H (u+z) = 0 := (Equiv.sum_comp (Equiv.addLeft u) H).trans mean
  have point (z : K) : H (u+z) * spike (slope κ z) =
      (if z = 0 then (q+1)*H u else 0) - H (u+z) := by
    by_cases h : z = 0
    · simp only [h,slope,direction,ite_true,spike,add_zero]
      ring
    simp [slope,direction,h,spike]
  simp [perturb,point,sum_sub_distrib,shift]

include hz

lemma return_one (κ : K) : perturb H κ spike (some 0) = 0 := by
  rw [perturb_spike H mean,hz,mul_zero,mul_zero]

private lemma perturb_spike_slope (κ z : K) :
    perturb H κ spike (slope κ z) = 2/q * ((q+1)*H (κ/z)) := by
  by_cases h : z = 0
  · simp [h,slope,direction,perturb,hz]
  rw [show slope κ z = some (κ/z) by simp [slope,direction,h],perturb_spike H mean]

include hκ

/-- Reindex the second application by the involution y ↦ κ/y, including zero. -/
lemma perturb_twice (u : K) :
    E (E spike) (some u) = 4*(q+1)/q^2 * ∑ y, H y * H (u+κ/y) := by
  let e := (Equiv.inv K).trans (Equiv.mulLeft₀ κ hκ)
  have eq (y : K) : e y = κ/y := by simp [e,div_eq_mul_inv]
  rw [perturb,← Equiv.sum_comp e (fun z => H (u+z) * E spike (slope κ z)),mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [eq,perturb_spike_slope H hz mean,div_div_cancel₀ hκ]
  ring

theorem return_two : E (E spike) (some 0) = 4*(q+1)/q^2 * corr H κ := by
  simp only [perturb_twice H hz mean hκ,zero_add,corr]

theorem return_three : E (E (E spike)) (some 0) = 8*(q+1)/q^3 * thirdCorr H κ := by
  rw [perturb,thirdCorr,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = 0
  · simp [h,hz]
  rw [zero_add,show slope κ x = some (κ/x) by simp [slope,direction,h],
    perturb_twice H hz mean hκ]
  simp only [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

/-- The score in the coefficient choice is a positive rescaling of a₂−a₃. -/
theorem return_score :
    E (E spike) (some 0) - E (E (E spike)) (some 0) =
      4*(q+1)/q^3 * (q * corr H κ - 2 * thirdCorr H κ) := by
  rw [return_two H hz mean hκ,return_three H hz mean hκ]
  have hq : 0 < q := by positivity
  field_simp
  ring

omit hκ in
/-- The correlation estimates give a coefficient with a positive return difference. -/
theorem choose_returns (energy : ∑ x, H x^2 = q) {U B c : ℝ} (hu : 0 < U) (hb : 0 < B)
    (hc : 0 < c) (uniform : ∀ κ : K, κ ≠ 0 → |corr H κ| ≤ U)
    (rms : ∑ κ, thirdCorr H κ ^ 2 ≤ q * B^2) (room : 2*U*(c+2*B) < q^2) :
    ∃ a : K, a ≠ 0 ∧
      let T := perturb H a
      4*(q+1)/q^3 * c < T (T spike) (some 0) - T (T (T spike)) (some 0) := by
  obtain ⟨a,ha,h⟩ := choose_coefficient H hz mean energy hu hb hc uniform rms room
  refine ⟨a,ha,?_⟩
  dsimp only
  rw [return_score H hz mean ha]
  exact mul_lt_mul_of_pos_left h (by positivity)

end KeyAlternating.Homogeneous
