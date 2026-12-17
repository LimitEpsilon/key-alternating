import KeyAlternating.Decay
import KeyAlternating.TagCorrelation

/-!
# Odd widths with an unchanged tag permutation

The two bit channels cancel on every shared gap if the added bits are opposite.
The modified reverse correlations change only the fifth row of the leading map.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

/-- The reverse correlations have leading coefficients 1, 1/2 and -1/2. -/
noncomputable def leading (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  Function.update (oddMap z) 4 (z 1 / 2 - z 2 / 4 + z 3 / 4 - z 5 / 2)

theorem equal_after_step (z : Fin 6 → ℝ) : leading z 1 = leading z 2 := by
  norm_num [leading, oddMap]

theorem agrees (z : Fin 6 → ℝ) (h : z 1 = z 2) : leading z = oddMap z := by
  have eq : z 1 / 2 - z 2 / 4 + z 3 / 4 - z 5 / 2 = oddMap z 4 := by
    norm_num [oddMap, h]
    ring
  rw [leading, eq, Function.update_eq_self]

/-- A change of the input absorbs the extra term in the fifth row. -/
noncomputable def shift (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let t := z 1 - z 2
  ![z 0 - t, z 1 + 2*t, z 2, z 3, z 4, z 5 - t]

theorem factor (z : Fin 6 → ℝ) : leading z = oddMap (shift z) := by
  funext i
  fin_cases i <;> norm_num [leading, Function.update_apply, shift, oddMap] <;> ring

/-- After the first step the old and new maps agree, so the block length is unchanged. -/
theorem cancel (z : Fin 6 → ℝ) : leading^[5] z = 0 := by
  have step (k : ℕ) : leading^[k+1] z = oddMap^[k+1] (shift z) := by
    induction k with
    | zero => exact factor z
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' oddMap (k+1)]
      exact agrees _ (by rw [Function.iterate_succ_apply']; rfl)
  exact (step 4).trans (odd_cancel _)

variable {I : Type*} [AddCommGroup I] [Module (ZMod 2) I]
    (d : I ≃+ Dual (ZMod 2) I)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    (F : Equiv.Perm K) (g : K → I) (e : K)

/-- The doubly signed Walsh sum, before deleting the zero mask. -/
noncomputable def gapWeight (b : I) : ℝ :=
  ∑ i, (∑ j, tagKernel d hK F g b i j * Even.psi hK (e*j)) * Even.psi hK (e*i)

/-- Only pairs with the same input and output gap contribute. -/
theorem gapWeight_eq [Fintype I] [DecidableEq I] [Module (ZMod 2) K] (hn : n ≠ 0) (b : I) :
    gapWeight d hK F g e b =
      ∑ x ∈ univ.filter (fun x => F x + F (x+e) = e), (chi (d b (g x + g (x+e))) : ℝ) := by
  have hr : 0 < (Fintype.card K : ℝ) := by positivity
  simp only [gapWeight, tag_row_signed d hK hn F g b, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm, sum_div, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have eq (i : K) : tagCharacter d hK F g b i x * tagCharacter d hK F g b i (x+e) *
      Even.psi hK (e*i) =
      (chi (d b (g x + g (x+e))) : ℝ) * Even.psi hK ((F x + F (x+e) + e)*i) := by
    simp only [tagCharacter, map_add, chi_add, add_mul, Even.psi_add, Int.cast_mul, mul_comm i]
    ring
  simp only [eq, ← mul_sum, ← Int.cast_sum, Even.sum_psi_mul hK hn, Even.add_eq_zero_iff_eq']
  split_ifs <;> simp [hr.ne']

/-- Opposite bits suffice at a shared gap. The tag itself needs no repair. -/
theorem gap_cancel [Fintype I] [DecidableEq I] [Module (ZMod 2) K] (hn : n ≠ 0) (b : I)
    (flip : ∀ x, F x + F (x+e) = e → d b (g x + g (x+e)) = 1) :
    gapWeight d hK F g e 0 + gapWeight d hK F g e b = 0 := by
  rw [gapWeight_eq d hK F g e hn, gapWeight_eq d hK F g e hn, ← sum_add_distrib]
  refine sum_eq_zero fun x hx => ?_
  rw [flip x (mem_filter.mp hx).2]
  simp [chi]

section Inversion

variable {X : Type*} [Field X] [CharP X 2]
    (χ : X → ℝ) (flip : ∀ x, χ (x + 1) = -χ x)

/-- In coordinates where the tag is inversion, this pairs inputs at output gap one. -/
def partner (X : Type*) [Field X] : Equiv.Perm X :=
  (Equiv.inv X).trans ((Equiv.addRight 1).trans (Equiv.inv X))

omit [CharP X 2] in
lemma partner_apply (x : X) : partner X x = (x⁻¹ + 1)⁻¹ := rfl

lemma partner_eq {x : X} (hx : x ≠ 0) (hx' : x ≠ 1) :
    partner X x = (x + 1)⁻¹ + 1 := by
  have h : x + 1 ≠ 0 := by rwa [← CharTwo.sub_eq_add, sub_ne_zero]
  rw [partner_apply]
  calc
    _ = x / (x + 1) := by rw [← inv_div, add_div, div_self hx, one_div, add_comm]
    _ = _ := by
      rw [add_comm (x+1)⁻¹ 1, ← CharTwo.sub_eq_add 1]
      field_simp
      ring

include flip

/-- Reindex by the reverse partner. Only zero and one change their summands. -/
theorem correlation [Fintype X] [DecidableEq X] (h₀ : χ 0 = 1) :
    ∑ x, χ x⁻¹ * χ (x + 1)⁻¹ = (∑ x, χ x * χ x⁻¹) - 4 := by
  have h₁ : χ 1 = -1 := by simpa [h₀] using flip 0
  let f := fun x => χ x * χ x⁻¹
  have eq (x : X) : χ x⁻¹ * χ (x + 1)⁻¹ =
      f (partner X x) - (if x = 0 then 2 else 0) - (if x = 1 then 2 else 0) := by
    by_cases h : x = 0
    · norm_num [h, f, partner_apply, h₀, h₁]
    by_cases h' : x = 1
    · simp [h', f, partner_apply, h₀, h₁, CharTwo.add_self_eq_zero]
      norm_num
    have hi : (partner X x)⁻¹ = x⁻¹ + 1 := by rw [partner_apply, inv_inv]
    unfold f
    rw [hi, partner_eq h h', flip, flip, ite_eq_right h, ite_eq_right h']
    ring
  rw [sum_congr rfl (fun x _ => eq x)]
  simp only [sum_sub_distrib, Equiv.sum_comp (partner X) f, sum_ite_eq', mem_univ, ite_true]
  change (∑ x, f x) - 2 - 2 = (∑ x, f x) - 4
  ring

/-- The sign used to select one side of both kinds of edge. -/
def color (x : X) : ℝ := χ x * χ x⁻¹ * χ (x + 1)⁻¹

theorem color_forward (x : X) : color χ (x + 1) = -color χ x := by
  rw [color, color, flip, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  ring

theorem color_reverse (x : X) : color χ (partner X x) = -color χ x := by
  by_cases hx : x = 0
  · rw [show partner X x = x + 1 by simp [partner_apply, hx], color_forward χ flip]
  by_cases hx' : x = 1
  · rw [show partner X x = x + 1 by simp [partner_apply, hx', CharTwo.add_self_eq_zero],
      color_forward χ flip]
  have hi : (partner X x)⁻¹ = x⁻¹ + 1 := by rw [partner_apply, inv_inv]
  rw [color, color, hi, partner_eq hx hx', add_assoc, CharTwo.add_self_eq_zero,
    add_zero, inv_inv, flip, flip, flip]
  ring

end Inversion

end KeyAlternating.CompactOdd
