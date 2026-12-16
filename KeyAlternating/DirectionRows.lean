import KeyAlternating.Directions

/-!
# Transition rows for finite directions

For differences (u,1), the second input word y leaves both endpoints
away from zero unless y is 0 or 1. On every ordinary row the second
output difference is an affine permutation of the first input word.
The two exceptional rows have equal sums by exchange of endpoints.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

private lemma sum_direction_affine {d m : K} (hd : d ≠ 0) (hm : m ≠ 0)
    (κ b : K) (X : Option K → ℝ) :
    ∑ x, X (direction (κ*d, m*x+b)) = ∑ z, X (slope κ z) := by
  have normalize (z : K) : direction (κ*d,z) = slope κ (z/d) := by
    by_cases hz : z = 0
    · simp [direction, slope, hz]
    simp only [direction, slope, ite_eq_right hz, ite_eq_right (div_ne_zero hz hd),
      div_div_eq_mul_div]
  let E := ((Equiv.mulLeft₀ m hm).trans (Equiv.addRight b)).trans
    (Equiv.mulRight₀ d⁻¹ (inv_ne_zero hd))
  simp only [normalize, div_eq_mul_inv]
  exact Equiv.sum_comp E (fun z => X (slope κ z))

variable [CharP K 2]

/-- The q−2 ordinary rows give uniform directions away from the vertical.
The two remaining rows give the translated direction polynomial. -/
theorem directionRow_finite (f g : Equiv.Perm K) (hf : f 0 = 0)
    (hm : ∀ t x, f (t*x) = f t * f x) (hg : ∀ t, f t = t * g t)
    {κ : K} (hκ : κ ≠ 0) (c u : K) (X : Option K → ℝ) :
    directionRow (perm f hf hκ c) (u,1) X =
      ((Fintype.card K : ℝ)-2) * (∑ z, X (slope κ z)) +
      2 * ∑ x, X (slope κ (u + (x + f x + c))) := by
  let P := perm f hf hκ c
  let row := fun y : K => ∑ x, X (direction (P ((x,y)+(u,1)) - P (x,y)))
  let A := ∑ z, X (slope κ z)
  let B := ∑ x, X (slope κ (u + (x + f x + c)))
  have regular (x y : K) (hy : y ≠ 0) : P (x,y) = (κ*f y, x*g y + c*f y) := by
    have e : f y / y = g y := by rw [hg, mul_div_cancel_left₀ _ hy]
    simp [P, perm, hy, e]
  have ordinary (y : K) (hy : y ≠ 0) (hy1 : y ≠ 1) : row y = A := by
    have hy' : y + 1 ≠ 0 := by rwa [Ne, Even.add_eq_zero_iff_eq']
    let d := f (y+1) - f y
    let m := g (y+1) - g y
    let b := u * g (y+1) + c*d
    have hd : d ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp))
    have hm' : m ≠ 0 := sub_ne_zero.mpr (g.injective.ne (by simp))
    have e (x : K) : P ((x,y)+(u,1)) - P (x,y) = (κ*d, m*x+b) := by
      change P (x+u,y+1) - P (x,y) = _
      rw [regular _ _ hy', regular _ _ hy]
      apply Prod.ext
      · change κ*f (y+1) - κ*f y = κ*d
        rw [← mul_sub]
      · change (x+u)*g (y+1) + c*f (y+1) - (x*g y + c*f y) = m*x+b
        unfold b m d
        ring
    unfold row A
    simp_rw [e]
    exact sum_direction_affine hd hm' κ b X
  have zero : row 0 = B := by
    have f1 : f 1 = 1 := by
      obtain ⟨x,hx⟩ := f.surjective 1
      simpa [hx] using (hm 1 x).symm
    apply sum_congr rfl
    intro x _
    have e : P ((x,0)+(u,1)) - P (x,0) = (κ, u + (x + f x + c)) := by
      apply Prod.ext <;> simp [P, perm, hf, f1, sub_eq_add_neg, CharTwo.neg_eq]
      ring
    rw [e]
    rfl
  have one : row 1 = B := by
    rw [← zero]
    let Y := fun x => X (direction (P ((x,0)+(u,1)) - P (x,0)))
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight u) Y)
    apply sum_congr rfl
    intro x _
    have swap : P ((x,1)+(u,1)) - P (x,1) =
        -(P ((x+u,0)+(u,1)) - P (x+u,0)) := by
      rw [neg_sub]
      simp [add_assoc, CharTwo.add_self_eq_zero]
    have neg (z : K × K) : -z = z := by ext <;> simp [CharTwo.neg_eq]
    rw [swap, neg]
    rfl
  have each (y : K) : row y =
      A + (if y = 0 then B-A else 0) + (if y = 1 then B-A else 0) := by
    by_cases h : y = 0
    · simp [h, zero]
    by_cases h' : y = 1
    · simp [h', one]
    simp [ordinary y h h', h, h']
  rw [directionRow, Fintype.sum_prod_type, sum_comm]
  change ∑ y, row y = ((Fintype.card K : ℝ)-2) * A + 2 * B
  simp only [each, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  ring

end KeyAlternating.Homogeneous
