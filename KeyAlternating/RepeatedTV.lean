import KeyAlternating.Multiplier
import KeyAlternating.SupportTV

/-!
# One-step distance for the repeated multiplier

A change to the data word alone leaves both the tag output and the optional bit
unchanged before the final additive map. This confines the derivative to at
most as many outputs as there are nonzero data words.
-/

open Finset

namespace KeyAlternating

variable {X I : Type*} [Field X] [DecidableEq X] [AddCommGroup I]
    [Fintype X] [Fintype I] [DecidableEq I] [Module (ZMod 2) X] [Module (ZMod 2) I]
    (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X} (ha : a ≠ 0)
    (c : X) (L : (X × X × I) ≃+ (X × X × I))

local notation "r" => (Fintype.card X : ℝ)
local notation "N" => (Fintype.card (X × X × I) : ℝ)

/-- A data-only difference has at most r−1 attainable outputs. -/
theorem repeated_worst_one_sharp :
    1 - (r - 1) / (N - 1) ≤ worst (repeated F g A ha c L) 1 := by
  let P := repeated F g A ha c L
  let d : X × X × I := (a, 0, 0)
  have hd : d ≠ 0 := by simp [d, Prod.mk_eq_zero, ha]
  have hn : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨d,0,hd⟩
  have sub : rowSupport P d ⊆ (univ.erase (0 : X)).image (fun y => L (0,y,0)) := by
    intro b hb
    have pos : 0 < ddt P d b := (mem_filter.mp hb).2
    have nz : b ≠ 0 := by rintro rfl; simp [ddt_zero_right P hd] at pos
    obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
    have eq : P (z + d) - P z = b := (mem_filter.mp hz).2
    have h₁ : (L.symm b).1 = 0 := by
      rw [← eq]
      exact (repeated_tag F g A ha c L z d).mpr rfl
    have h₃ : (L.symm b).2.2 = 0 := by rw [← eq]; simp [P, repeated, d, map_sub]
    have h : L (0,(L.symm b).2.1,0) = b := by
      apply L.symm.injective
      rw [L.symm_apply_apply, ← h₁, ← h₃]
    refine mem_image.mpr ⟨(L.symm b).2.1, mem_erase.mpr ⟨?_, mem_univ _⟩, h⟩
    intro hz
    apply nz
    rw [← h, hz]
    exact map_zero L
  have bound := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ] at bound
  refine le_trans ?_ (tv_le_worst P 1 hd)
  rw [tv_one_eq_support P hd]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by linarith)
  rw [le_sub_iff_add_le]
  have hr := Fintype.card_pos (α := X)
  exact_mod_cast (show #(rowSupport P d) + 1 ≤ Fintype.card X by omega)

/-- In both parities the worst one-step distance is at least 1−1/r. -/
theorem repeated_worst_one :
    1 - 1 / r ≤ worst (repeated F g A ha c L) 1 := by
  have hr : 1 < r := by exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨a,0,ha⟩
  have hi : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hN : r * r ≤ N := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hi
  apply le_trans _ (repeated_worst_one_sharp F g A ha c L)
  rw [sub_le_sub_iff_left, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

/-- The bound is already three quarters for a data word of at least two bits. -/
theorem repeated_worst_one_three_quarters (hr : 4 ≤ Fintype.card X) :
    3 / 4 ≤ worst (repeated F g A ha c L) 1 := by
  have hr' : 4 ≤ r := by exact_mod_cast hr
  apply le_trans _ (repeated_worst_one F g A ha c L)
  rw [le_sub_comm, div_le_iff₀ (by linarith)]
  linarith

end KeyAlternating
