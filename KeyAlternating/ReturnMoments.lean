import KeyAlternating.ChooseCoefficient
import KeyAlternating.FiberEnergy

/-!
# The direction polynomial and the two-return sum

The curve count gives the uniform estimate needed for the score. Its
mean and second-moment lower bound follow just from the two permutations
of powers and the singleton fiber.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)

lemma fiberExcess_zero (F : K → K) {a : K} (root : ∀ x, F x = 0 ↔ x = a) :
    fiberExcess F 0 = 0 := by
  have h : ({x | F x = 0} : Finset K) = {a} := by ext x; simp [root]
  simp [fiberExcess,h]

/-- Count the full affine solutions, including the patch at input zero. -/
theorem curve_card (F : K → K) (hz : fiberExcess F 0 = 0) {κ : K} (hk : κ ≠ 0) :
    (#{p : K × K | F p.1 * F p.2 = κ} : ℝ) = q - 1 + corr (fiberExcess F) κ := by
  let H := fiberExcess F
  let G := fun t => if t = 0 then 0 else H (κ/t) + 1
  have row (x : K) : ∑ y, (if F x * F y = κ then (1:ℝ) else 0) = G (F x) := by
    by_cases h : F x = 0
    · simp [G,h,Ne.symm hk]
    have iff (y : K) : F x * F y = κ ↔ F y = κ/F x := by
      rw [eq_div_iff h,mul_comm]
    simp only [G,ite_eq_right h,H,fiberExcess,sub_add_cancel,iff,sum_boole]
  have regroup : ∑ x, G (F x) = ∑ z, (H z + 1) * G z := by
    have p (z : K) : (H z + 1) * G z = ∑ x, if F x = z then G z else 0 := by
      simp [H,fiberExcess,← sum_filter]
    rw [sum_congr rfl (fun z _ => p z),sum_comm]
    simp
  have point (z : K) : (H z + 1) * G z =
      H z * H (κ/z) + H z + H (κ/z) + 1 - (if z = 0 then 1 else 0) := by
    by_cases h : z = 0
    · simp [h,G,H,hz]
    simp only [G,ite_eq_right h]
    ring
  have mean : ∑ z, H z = 0 := sum_fiberExcess F
  have mean' : ∑ z, H (κ/z) = 0 := by
    simpa [div_eq_mul_inv] using
      (Equiv.sum_comp ((Equiv.inv K).trans (Equiv.mulLeft₀ κ hk)) H).trans mean
  have count : (#{p : K × K | F p.1 * F p.2 = κ} : ℝ) = ∑ x, G (F x) := by
    rw [← sum_boole,Fintype.sum_prod_type]
    exact sum_congr rfl (fun x _ => row x)
  rw [count,regroup,sum_congr rfl (fun z _ => point z)]
  simp only [sum_sub_distrib,sum_add_distrib,mean,mean',sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left (mem_univ _)]
  change corr H κ + 0 + 0 + q*1 - 1 = q - 1 + corr H κ
  ring

/-- With q−1 coefficients, the mean square of S₂ is at least q²/(q−1). -/
theorem return_moments (f g : Equiv.Perm K) (hm : ∀ t x, f (t*x) = f t * f x)
    (hg : ∀ t, f t = t * g t) (c a : K)
    (root : ∀ x, x + f x + c = 0 ↔ x = a) :
    let H := fiberExcess (fun x => x + f x + c)
    ∑ κ ∈ univ.erase (0:K), corr H κ = 0 ∧
    q^2 ≤ ∑ κ ∈ univ.erase (0:K), corr H κ ^ 2 := by
  intro H
  have hz : H 0 = 0 := fiberExcess_zero _ root
  have energy : ∑ x, H x^2 = q := sum_sq_fiberExcess f g hm hg c
  rw [sum_erase _ (corr_zero H hz),sum_erase _ (by rw [corr_zero H hz]; norm_num)]
  exact ⟨corr_mean H hz (sum_fiberExcess _),energy ▸ corr_energy_le H hz⟩

end KeyAlternating.Homogeneous
