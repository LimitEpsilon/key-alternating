import KeyAlternating.Homogeneous

/-!
# Fiber sizes of the direction polynomial

For the power permutations f and g of exponents d and d−1, distinct inputs
x and y with the same value of x + f x + c are determined by x / (y − x).
Each ratio gives one ordered collision. The count is the sum of squares of
the centered fiber sizes.
-/

open Finset

namespace KeyAlternating.Homogeneous

section Fibers

variable {K : Type*} [Fintype K] [DecidableEq K] (F : K → K)

/-- The excess of a fiber size over the mean fiber size one. -/
noncomputable def fiberExcess (z : K) : ℝ := (#{x | F x = z} : ℝ) - 1

/-- The mean fiber size of a map from a finite set to itself is one. -/
theorem sum_fiberExcess : ∑ z, fiberExcess F z = 0 := by
  unfold fiberExcess
  rw [sum_sub_distrib, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp

/-- The second moment counts ordered collisions with distinct inputs. -/
theorem sum_sq_fiberExcess_eq_collisions :
    ∑ z, (fiberExcess F z)^2 = (#{p : K × K | p.1 ≠ p.2 ∧ F p.1 = F p.2} : ℝ) := by
  let C : Finset (K × K) := {p | p.1 ≠ p.2 ∧ F p.1 = F p.2}
  have point (z : K) :
      (fiberExcess F z)^2 + fiberExcess F z = (#{p ∈ C | F p.1 = z} : ℝ) := by
    have e : {p ∈ C | F p.1 = z} = ({x | F x = z} : Finset K).offDiag := by
      ext p
      simp only [C, mem_filter, mem_offDiag, mem_univ, true_and]
      grind
    have le (n : ℕ) : n ≤ n*n := by
      by_cases hn : n = 0
      · simp [hn]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
    rw [e, offDiag_card, Nat.cast_sub (le _), Nat.cast_mul]
    unfold fiberExcess
    ring
  have h := sum_congr (s₁ := univ) rfl (fun z _ => point z)
  rw [sum_add_distrib, sum_fiberExcess, add_zero, ← Nat.cast_sum,
    sum_card_fiberwise_eq_card_filter] at h
  simpa [C] using h

end Fibers

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f g : Equiv.Perm K) (hm : ∀ t x, f (t*x) = f t * f x)
    (hg : ∀ t, f t = t * g t) (c : K)

include hm hg

/-- For each z there is exactly one nonzero scale a such that az and a(z+1)
give the same value of the direction polynomial. -/
theorem collision_count :
    #{p : K × K | p.1 ≠ p.2 ∧ p.1 + f p.1 + c = p.2 + f p.2 + c} = Fintype.card K := by
  let F := fun x : K => x + f x + c
  let A := fun z : K => g.symm (f z - f (z+1))⁻¹
  have nz (z : K) : f z - f (z+1) ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp))
  have g0 : g 0 = 0 := by
    have e : g.symm 0 = 0 := f.injective (by rw [hg, g.apply_symm_apply, mul_zero, hg, zero_mul])
    exact (congrArg g e.symm).trans (g.apply_symm_apply _)
  have anz (z : K) : A z ≠ 0 := by
    intro h
    have e : g (A z) = 0 := by rw [h, g0]
    exact inv_ne_zero (nz z) (by simpa [A] using e)
  have coll (z a : K) (ha : a ≠ 0) : F (a*z) = F (a*(z+1)) ↔ a = A z := by
    rw [← g.apply_eq_iff_eq (x := a) (y := A z)]
    unfold F A
    rw [hm, hm, hg a, g.apply_symm_apply, ← mul_eq_one_iff_eq_inv₀ (nz z)]
    constructor
    · intro h
      apply mul_left_cancel₀ ha
      linear_combination h
    · intro h
      linear_combination a*h
  change #{p : K × K | p.1 ≠ p.2 ∧ F p.1 = F p.2} = _
  rw [← card_univ]
  refine card_bij' (fun p _ => p.1 / (p.2 - p.1))
    (fun z _ => (A z * z, A z * (z+1))) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro z _
    refine mem_filter.mpr ⟨mem_univ _, ?_, (coll z (A z) (anz z)).mpr rfl⟩
    exact fun h => (show z ≠ z+1 by simp) (mul_left_cancel₀ (anz z) h)
  · rintro ⟨x,y⟩ hp
    obtain ⟨hxy,h⟩ := (mem_filter.mp hp).2
    let a := y-x
    let z := x/a
    have ha : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have ex : a*z = x := mul_div_cancel₀ _ ha
    have ey : a*(z+1) = y := by rw [mul_add, ex, mul_one]; unfold a; ring
    have e : a = A z := (coll z a ha).mp (by rw [ex, ey]; exact h)
    change (A z * z, A z * (z+1)) = (x,y)
    rw [← e, ex, ey]
  · intro z _
    change A z*z / (A z*(z+1) - A z*z) = z
    rw [mul_add, mul_one, add_sub_cancel_left, mul_div_cancel_left₀ _ (anz z)]

/-- The direction polynomial has exactly one unit of mean squared fiber excess. -/
theorem sum_sq_fiberExcess :
    ∑ z, (fiberExcess (fun x => x + f x + c) z)^2 = (Fintype.card K : ℝ) := by
  rw [sum_sq_fiberExcess_eq_collisions, collision_count f g hm hg c]

end KeyAlternating.Homogeneous
