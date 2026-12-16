import KeyAlternating.FiberEnergy
import KeyAlternating.SlopeSum

/-!
# A singleton fiber of the direction polynomial

If every input has a distinct partner in its fiber, scaling those pairs
realizes every nonzero slope from 1. The slope at 1 is zero by the field
division convention, so the slope map would be a permutation. Its sum
contradicts the odd-power slope identity.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (f g : Equiv.Perm K)

/-- A nonzero slope sum forces a singleton fiber at a nonzero value. -/
theorem singleton_fiber (hm : ∀ t x, f (t*x) = f t * f x) (hg : ∀ t, f t = t * g t)
    (hK : 2 < Fintype.card K)
    (hs : ∑ x ∈ univ.erase (1 : K), (f x - 1) / (x - 1) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃! x, x + f x + c = 0 := by
  have f0 : f 0 = 0 := by rw [hg, zero_mul]
  have f1 : f 1 = 1 := by
    obtain ⟨x,hx⟩ := f.surjective 1
    simpa [hx] using (hm 1 x).symm
  have g0 : g 0 = 0 := by
    have e : g.symm 0 = 0 := f.injective (by rw [hg, g.apply_symm_apply, mul_zero, f0])
    exact (congrArg g e.symm).trans (g.apply_symm_apply _)
  by_contra no
  have partner (t : K) : ∃ y, y ≠ t ∧ y + f y = t + f t := by
    by_contra none
    have uniq (y : K) (h : y + f y = t + f t) : y = t := by
      by_contra hy
      exact none ⟨y,hy,h⟩
    refine no ⟨t + f t, ?_, t, CharTwo.add_self_eq_zero _, ?_⟩
    · intro e
      have t0 := uniq 0 (by rw [f0, zero_add, e])
      have t1 := uniq 1 (by rw [f1, CharTwo.add_self_eq_zero, e])
      exact zero_ne_one (t0.trans t1.symm)
    · intro y hy
      exact uniq y ((Even.add_eq_zero_iff_eq' _ _).mp hy)
  let slope := fun x : K => (f x - 1) / (x - 1)
  have s1 : slope 1 = 0 := by simp [slope]
  have surj : Function.Surjective slope := by
    intro b
    by_cases hb : b = 0
    · exact ⟨1, s1.trans hb.symm⟩
    obtain ⟨t,ht⟩ := g.surjective (-b)⁻¹
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [g0] at ht
      exact inv_ne_zero (neg_ne_zero.mpr hb) ht.symm
    obtain ⟨y,hy,he⟩ := partner t
    let x := y/t
    have tx : t*x = y := mul_div_cancel₀ _ ht0
    have hx : x ≠ 1 := by
      intro h
      exact hy (by rw [← tx, h, mul_one])
    have ec : x + g t * f x = 1 + g t := by
      apply mul_left_cancel₀ ht0
      rw [mul_add, mul_add, mul_one, ← mul_assoc, ← hg, ← hm, tx]
      exact he
    have eb : g t * b = -1 := by rw [ht, inv_neg, neg_mul, inv_mul_cancel₀ hb]
    refine ⟨x, (div_eq_iff (sub_ne_zero.mpr hx)).mpr ?_⟩
    linear_combination -b * ec + (f x - 1) * eb
  let E := Equiv.ofBijective slope surj.bijective_of_finite
  have total : ∑ x, slope x = 0 := (Equiv.sum_comp E (fun x => x)).trans (sum_field hK)
  exact hs ((Finset.sum_erase univ s1).trans total)

/-- For an odd exponent below the group order, the slope sum is one. -/
theorem power_singleton_fiber (hg : ∀ t, f t = t * g t) {d : ℕ} (hp : ∀ x, f x = x^d)
    (hd : Odd d) (hlt : d < Fintype.card K - 1) :
    ∃ c : K, c ≠ 0 ∧ ∃! x, x + f x + c = 0 := by
  have hm (t x : K) : f (t*x) = f t * f x := by simp [hp, mul_pow]
  have hK : 2 < Fintype.card K := by
    obtain ⟨k,rfl⟩ := hd
    omega
  apply singleton_fiber f g hm hg hK
  simp_rw [hp]
  rw [slope_sum hd hlt]
  exact one_ne_zero

end KeyAlternating.Homogeneous
