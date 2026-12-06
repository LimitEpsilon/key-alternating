import KeyAlternating.Optimal

/-!
# A lower bound from a subgroup that the derivatives keep

This file gives a lower bound on the one-step factor from a subgroup `S` of size `h`, with
`N = h ^ 2`. Suppose each nonzero `a ∈ S` has at least `2 * h` inputs `x` with
`P (x + a) - P x ∈ S`. Then the one-step factor is at least `((h + 2) / N) ^ 2`. `InversePair.lean`
applies this to the permutations of a field that commute with `x ↦ x ^ h`.

## Main results

* `subspace_bound`: the lower bound `((h + 2) / N) ^ 2 ≤ c` on the one-step factor `c`.
* `sum_ddt_rect`: the sum of the difference table over `A × B` counts the pairs `(x, y)` with
  `y - x ∈ A` and `P y - P x ∈ B`.
* `rect_le`: let `A, B` be two sets of nonzero differences. The kernel mass on `A × B` differs
  from its mean by at most `√c` times the norms of the centered indicators.

## Notes

Test `c` with the centered indicator `1_A - p` on the nonzero differences, and apply the
Cauchy–Schwarz inequality against `1_B - q`. The rows and the columns of the kernel have sum 1,
so the pairing is the mass of the kernel on `A × B` minus its mean. For a subgroup `S`, take
`A = B = S ∖ 0`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Each column of the kernel has sum 1 over the nonzero input differences, at a nonzero
output difference. -/
lemma sum_kernel_left_nonzero (P : Equiv.Perm V) {b : V} (hb : b ≠ 0) :
    ∑ a ∈ univ.erase (0 : V), kernel P a b = 1 := by
  rw [← sum_kernel_left P b, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have : kernel P 0 b = 0 := law_eq_zero_of_ne _ _ fun u h => hb (by simpa using h.symm)
  rw [this, zero_add]

/-- Each row of the kernel has sum 1 over the nonzero output differences, at a nonzero input
difference. -/
lemma sum_kernel_right_nonzero (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) :
    ∑ b ∈ univ.erase (0 : V), kernel P a b = 1 := by
  rw [← sum_law (fun u : V => P (u + a) - P u), ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have : law (fun u : V => P (u + a) - P u) 0 = 0 := kernel_zero_right P ha
  rw [this, zero_add]; rfl

/-- **Rectangle sums count pairs.** The sum of the difference table over `A × B` is the number of
pairs `(x, y)` with `y - x ∈ A` and `P y - P x ∈ B`. For subgroups `L, L'`, this is
`Σ_c |Γ ∩ c| ^ 2` over the cosets `c` of `L × L'`, where `Γ` is the graph of `P`. -/
lemma sum_ddt_rect (P : Equiv.Perm V) (A B : Finset V) :
    ∑ a ∈ A, ∑ b ∈ B, ddt P a b =
      ∑ x, ∑ y, if y - x ∈ A ∧ P y - P x ∈ B then 1 else 0 := by
  have hrow : ∀ a, ∑ b ∈ B, ddt P a b = ∑ x, if P (x + a) - P x ∈ B then 1 else 0 := by
    intro a
    simp only [ddt, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  have h1 : ∑ a ∈ univ.filter (· ∈ A), (if a ∈ A ∧ P (x + a) - P x ∈ B then 1 else 0) =
      ∑ a ∈ A, (if P (x + a) - P x ∈ B then 1 else 0) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]
  have h2 : ∑ a ∈ univ.filter (fun a => ¬ a ∈ A),
      (if a ∈ A ∧ P (x + a) - P x ∈ B then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
  rw [h1, h2, add_zero]

local notation "N" => (Fintype.card V : ℝ)

/-- **Rectangle test.** Let `A, B` be sets of nonzero differences. If one step contracts by `c`,
then the mass of the kernel on `A × B` is close to its mean `|A| * |B| / (N - 1)`:
`(K(A, B) - |A| * |B| / (N - 1)) ^ 2 ≤ c * ‖1_A - p‖ ^ 2 * ‖1_B - q‖ ^ 2`, with
`‖1_A - p‖ ^ 2 = |A| - |A| ^ 2 / (N - 1)`. The proof tests `c` with the centered indicator of `A`
and applies the Cauchy–Schwarz inequality against the centered indicator of `B`. -/
theorem rect_le (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V) (A B : Finset V)
    (hA : (0 : V) ∉ A) (hB : (0 : V) ∉ B) {c : ℝ} (hc : Contracts P c) :
    (∑ a ∈ A, ∑ b ∈ B, kernel P a b - (A.card : ℝ) * B.card / (N - 1)) ^ 2 ≤
      c * ((A.card : ℝ) - (A.card : ℝ) ^ 2 / (N - 1)) *
        ((B.card : ℝ) - (B.card : ℝ) ^ 2 / (N - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set ind : V → ℝ := fun y => if y = 0 then 0 else 1
  have hind : ∑ y, ind y = N - 1 := by
    simp only [ind, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos]
    simp
  -- The centered indicators.
  have hcent : ∀ (S : Finset V), (0 : V) ∉ S →
      (∑ y, ((if y ∈ S then 1 else 0) - (S.card : ℝ) / (N - 1) * ind y) = 0) ∧
      (∑ y, ((if y ∈ S then 1 else 0) - (S.card : ℝ) / (N - 1) * ind y) ^ 2 =
        (S.card : ℝ) - (S.card : ℝ) ^ 2 / (N - 1)) ∧
      ((if (0 : V) ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N - 1) * ind 0 = 0) := by
    intro S hS
    have hsum1 : ∑ y : V, (if y ∈ S then (1 : ℝ) else 0) = S.card := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hmem : ∀ y, (if y ∈ S then (1 : ℝ) else 0) * ind y = if y ∈ S then 1 else 0 := by
      intro y
      by_cases hy : y ∈ S
      · have : y ≠ 0 := fun h => hS (h ▸ hy)
        simp [ind, hy, this]
      · simp [hy]
    refine ⟨?_, ?_, by simp [ind, hS]⟩
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hind]; field_simp; ring
    · have e : ∀ y, ((if y ∈ S then 1 else 0) - (S.card : ℝ) / (N - 1) * ind y) ^ 2 =
          (if y ∈ S then 1 else 0) - 2 * ((S.card : ℝ) / (N - 1)) * (if y ∈ S then 1 else 0)
            + ((S.card : ℝ) / (N - 1)) ^ 2 * ind y := by
        intro y
        have hi : ind y * ind y = ind y := by simp only [ind]; split_ifs <;> norm_num
        have hb : (if y ∈ S then (1 : ℝ) else 0) * (if y ∈ S then 1 else 0) =
            if y ∈ S then 1 else 0 := by split_ifs <;> norm_num
        have := hmem y
        linear_combination hb + ((S.card : ℝ) / (N - 1)) ^ 2 * hi
          - 2 * ((S.card : ℝ) / (N - 1)) * this
      simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hind]
      field_simp; ring
  obtain ⟨hAs, hAn, hA0⟩ := hcent A hA
  obtain ⟨-, hBn, -⟩ := hcent B hB
  set h : V → ℝ := fun y => (if y ∈ A then 1 else 0) - (A.card : ℝ) / (N - 1) * ind y
  set z : V → ℝ := fun b => ∑ a, h a * kernel P a b
  set y : V → ℝ := fun b => (if b ∈ B then 1 else 0) - (B.card : ℝ) / (N - 1) * ind b
  have hz := hc h hA0 hAs
  -- `z` has sum 0 and the value 0 at 0.
  have hzsum : ∑ b, z b = 0 := by
    show ∑ b, ∑ a, h a * kernel P a b = 0
    have hrow : ∀ a, ∑ b, kernel P a b = 1 := fun a => sum_law _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    exact hAs
  have hz0 : z 0 = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = 0
    · rw [ha, show h 0 = 0 from hA0, zero_mul]
    · rw [kernel_zero_right P ha, mul_zero]
  -- The inner product with the centered indicator of `B`.
  have hyz : ∑ b, y b * z b =
      ∑ a ∈ A, ∑ b ∈ B, kernel P a b - (A.card : ℝ) * B.card / (N - 1) := by
    have hind_z : ∑ b, ind b * z b = 0 := by
      have e : ∀ b, ind b * z b = z b - if b = 0 then z b else 0 := fun b => by
        by_cases hb : b = 0 <;> simp [ind, hb]
      simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        hzsum, hz0, sub_zero]
    have hBz : ∑ b, (if b ∈ B then 1 else 0) * z b = ∑ b ∈ B, z b := by
      simp_rw [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hcol : ∀ b ∈ B, z b = ∑ a ∈ A, kernel P a b - (A.card : ℝ) / (N - 1) := by
      intro b hb
      have hb0 : b ≠ 0 := fun h => hB (h ▸ hb)
      simp only [z, h, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter, mul_assoc, ← Finset.mul_sum]
      have : ∑ a, ind a * kernel P a b = 1 := by
        rw [← sum_kernel_left_nonzero P hb0, ← Finset.sum_erase (s := univ) (a := 0)
          (f := fun a => ind a * kernel P a b) (by simp [ind])]
        exact Finset.sum_congr rfl fun a ha => by simp [ind, Finset.ne_of_mem_erase ha]
      rw [this, mul_one]
    simp only [y, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hind_z,
      mul_zero, sub_zero, hBz]
    rw [Finset.sum_congr rfl hcol, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ y z
  rw [hyz, hBn] at hcs
  have hBpos : 0 ≤ (B.card : ℝ) - (B.card : ℝ) ^ 2 / (N - 1) := by
    rw [← hBn]; exact Finset.sum_nonneg fun b _ => sq_nonneg _
  calc _ ≤ ((B.card : ℝ) - (B.card : ℝ) ^ 2 / (N - 1)) * ∑ b, z b ^ 2 := hcs
    _ ≤ ((B.card : ℝ) - (B.card : ℝ) ^ 2 / (N - 1)) * (c * ∑ a, h a ^ 2) :=
        mul_le_mul_of_nonneg_left hz hBpos
    _ = _ := by rw [hAn]; ring

/-- **Subgroup bound.** Let `S` be a subgroup with `h` elements, `N = h ^ 2` and `h ≥ 2`. If each
nonzero `a ∈ S` has at least `2 * h` inputs `x` with `P (x + a) - P x ∈ S`, then the one-step
factor `c` satisfies `((h + 2) / N) ^ 2 ≤ c`. This is `rect_le` with `A = B = S ∖ 0`. -/
theorem subspace_bound (P : Equiv.Perm V) (S : Finset V) (h : ℕ) (hS0 : (0 : V) ∈ S)
    (hS : S.card = h) (hq : Fintype.card V = h ^ 2) (h2 : 2 ≤ h)
    (hcount : ∀ a ∈ S, a ≠ 0 → 2 * h ≤ #{x | P (x + a) - P x ∈ S})
    {c : ℝ} (hc : Contracts P c) :
    (((h : ℝ) + 2) / (Fintype.card V : ℝ)) ^ 2 ≤ c := by
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hN : (Fintype.card V : ℝ) = (h : ℝ) ^ 2 := by rw [hq]; push_cast; ring
  set H : Finset V := S.erase 0
  have hH : (H.card : ℝ) = h - 1 := by
    rw [Finset.card_erase_of_mem hS0, hS, Nat.cast_sub (by omega)]; simp
  have hHsub : ∀ y ∈ H, y ≠ 0 := fun y hy => Finset.ne_of_mem_erase hy
  -- Each row of the kernel puts mass at least `2 / h` on `H`.
  have hrowH : ∀ a ∈ H, (2 : ℝ) / h ≤ ∑ b ∈ H, kernel P a b := by
    intro a ha
    have ha0 := hHsub a ha
    have hcnt := hcount a (Finset.mem_of_mem_erase ha) ha0
    -- The count of `x` with a derivative in `S` is the sum of the table over `S ∖ 0`.
    have hfib : #{x | P (x + a) - P x ∈ S} = ∑ b ∈ H, ddt P a b := by
      have hmaps : ((({x | P (x + a) - P x ∈ S} : Finset V) : Set V)).MapsTo
          (fun x => P (x + a) - P x) (H : Set V) := by
        intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
        have hne : P (x + a) - P x ≠ 0 := by
          intro h0; apply ha0
          exact add_eq_left.mp (P.injective (sub_eq_zero.mp h0))
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hx⟩)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [ddt]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨h ▸ Finset.mem_of_mem_erase hb, h⟩
    have hsum : ∑ b ∈ H, kernel P a b =
        (#{x | P (x + a) - P x ∈ S} : ℝ) / (Fintype.card V : ℝ) := by
      rw [hfib, Nat.cast_sum, Finset.sum_div]
      simp only [kernel_eq]
    rw [hsum, hN, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * h : ℝ) ≤ #{x | P (x + a) - P x ∈ S} := by exact_mod_cast hcnt
    nlinarith
  have hK : ((h : ℝ) - 1) * (2 / h) ≤ ∑ a ∈ H, ∑ b ∈ H, kernel P a b := by
    calc ((h : ℝ) - 1) * (2 / h) = ∑ a ∈ H, (2 : ℝ) / h := by
          rw [Finset.sum_const, nsmul_eq_mul, hH]
      _ ≤ _ := Finset.sum_le_sum hrowH
  -- Apply the rectangle test and solve for `c`.
  have hr := rect_le P (by rw [hq]; nlinarith) H H (Finset.notMem_erase 0 S)
    (Finset.notMem_erase 0 S) hc
  rw [hH, hN] at hr
  rw [hN]
  have hh1 : (0 : ℝ) < (h : ℝ) - 1 := by linarith
  set Y : ℝ := ((h : ℝ) - 1) - ((h : ℝ) - 1) ^ 2 / ((h : ℝ) ^ 2 - 1)
  have hY : Y = ((h : ℝ) - 1) * h / (h + 1) := by
    simp only [Y]
    have : (h : ℝ) ^ 2 - 1 = ((h : ℝ) - 1) * (h + 1) := by ring
    rw [this]; field_simp; ring
  have hYpos : 0 < Y := by rw [hY]; positivity
  set X : ℝ := ∑ a ∈ H, ∑ b ∈ H, kernel P a b - ((h : ℝ) - 1) * ((h : ℝ) - 1) / ((h : ℝ) ^ 2 - 1)
  have hXY : ((h : ℝ) + 2) / (h : ℝ) ^ 2 * Y ≤ X := by
    have e : ((h : ℝ) + 2) / (h : ℝ) ^ 2 * Y =
        ((h : ℝ) - 1) * (2 / h) - ((h : ℝ) - 1) * ((h : ℝ) - 1) / ((h : ℝ) ^ 2 - 1) := by
      rw [hY]
      have : (h : ℝ) ^ 2 - 1 = ((h : ℝ) - 1) * (h + 1) := by ring
      rw [this]; field_simp; ring
    rw [e]; simp only [X]; linarith
  have hsq : (((h : ℝ) + 2) / (h : ℝ) ^ 2 * Y) ^ 2 ≤ c * Y * Y := by
    calc _ ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hXY 2
      _ ≤ c * Y * Y := hr
  have : (((h : ℝ) + 2) / (h : ℝ) ^ 2) ^ 2 * (Y * Y) ≤ c * (Y * Y) := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

end KeyAlternating
