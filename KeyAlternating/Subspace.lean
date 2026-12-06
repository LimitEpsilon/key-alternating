import KeyAlternating.Optimal

/-!
# A lower bound from a subgroup that the derivatives keep

This file gives a lower bound on the one-step factor from a subgroup `S` of size `h`, with
`N = h ^ 2`. Suppose each nonzero `a ∈ S` has at least `2 * h` inputs `x` with
`P (x + a) - P x ∈ S`. Then the one-step factor is at least `((h + 2) / N) ^ 2`. `InversePair.lean`
applies this to the permutations of a field that commute with `x ↦ x ^ h`.

## Main results

* `subspace_bound`: the lower bound `((h + 2) / N) ^ 2 ≤ c` on the one-step factor `c`.

## Notes

The test vector is `f = 1_{S ∖ 0} - p` on the nonzero differences, with `p = 1 / (h + 1)`. It has
sum 0. The Cauchy–Schwarz inequality gives `c ≥ (⟨f, f K⟩ / ‖f‖²) ^ 2`. The rows and the columns of
the kernel have sum 1, so `⟨f, f K⟩ / ‖f‖² = (Pr[S | S] - p) / (1 - p) ≥ (h + 2) / N`.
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

/-- **Subgroup bound.** Let `S` be a subgroup with `h` elements, `N = h ^ 2` and `h ≥ 2`. If each
nonzero `a ∈ S` has at least `2 * h` inputs `x` with `P (x + a) - P x ∈ S`, then the one-step
factor `c` satisfies `((h + 2) / N) ^ 2 ≤ c`. -/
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
  set p : ℝ := 1 / ((h : ℝ) + 1)
  set ind : V → ℝ := fun y => if y = 0 then 0 else 1
  set iH : V → ℝ := fun y => if y ∈ H then 1 else 0
  set f : V → ℝ := fun y => iH y - p * ind y
  have hHsub : ∀ y ∈ H, y ≠ 0 := fun y hy => Finset.ne_of_mem_erase hy
  have hind : ∑ y, ind y = (h : ℝ) ^ 2 - 1 := by
    simp only [ind, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, hN]
    simp
  have hiH : ∑ y, iH y = (h : ℝ) - 1 := by
    simp only [iH, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hH]
  have hp : p * ((h : ℝ) ^ 2 - 1) = h - 1 := by
    simp only [p]; field_simp; ring
  have f0 : f 0 = 0 := by
    simp [f, iH, ind, H]
  have fsum : ∑ y, f y = 0 := by
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, hiH, hind, hp, sub_self]
  -- The squared norm of `f`.
  have hnorm : ∑ y, f y ^ 2 = ((h : ℝ) - 1) * (1 - p) := by
    have : ∀ y, f y ^ 2 = iH y * (1 - 2 * p) + p ^ 2 * ind y := by
      intro y
      by_cases hy0 : y = 0
      · have : y ∉ H := fun hy => hHsub y hy hy0
        subst hy0
        simp [f, iH, ind, this]
      · by_cases hyH : y ∈ H
        · simp [f, iH, ind, hy0, hyH]; ring
        · simp [f, iH, ind, hy0, hyH]
    simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hiH, hind]
    have : p ^ 2 * ((h : ℝ) ^ 2 - 1) = p * (h - 1) := by rw [sq, mul_assoc, hp]
    rw [this]; ring
  -- The pairing `⟨f, f K⟩`.
  set g : V → ℝ := fun b => ∑ a, f a * kernel P a b
  have hrowH : ∀ a ∈ H, ∑ b, iH b * kernel P a b ≥ 2 / h := by
    intro a ha
    have ha0 := hHsub a ha
    have haS : a ∈ S := Finset.mem_of_mem_erase ha
    have hcnt := hcount a haS ha0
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
    have hsum : ∑ b, iH b * kernel P a b =
        (#{x | P (x + a) - P x ∈ S} : ℝ) / (Fintype.card V : ℝ) := by
      rw [hfib, Nat.cast_sum, Finset.sum_div]
      simp only [iH, ite_mul, one_mul, zero_mul, kernel_eq]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, hN, ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * h : ℝ) ≤ #{x | P (x + a) - P x ∈ S} := by exact_mod_cast hcnt
    nlinarith
  have hpair : ∑ b, f b * g b ≥ ((h : ℝ) - 1) * (2 / h - p) := by
    -- Expand both copies of `f` and use the sums of the rows and the columns.
    have e1 : ∑ b, f b * g b = ∑ a, ∑ b, f a * f b * kernel P a b := by
      simp only [g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e1]
    have hK00 : kernel P 0 0 = 1 := by
      simp [kernel, law]
    have hK0b : ∀ b : V, b ≠ 0 → kernel P 0 b = 0 := fun b hb =>
      law_eq_zero_of_ne _ _ fun u h => hb (by simpa using h.symm)
    have hrows : ∀ a, ∑ b, ind b * kernel P a b = ind a := by
      intro a
      have e : ∀ b, ind b * kernel P a b = kernel P a b - (if b = 0 then kernel P a b else 0) :=
        fun b => by by_cases hb : b = 0 <;> simp [ind, hb]
      simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [show ∑ b, kernel P a b = 1 from sum_law _]
      by_cases ha : a = 0
      · subst ha; simp [ind, hK00]
      · simp [ind, ha, kernel_zero_right P ha]
    have hcols : ∀ b, ∑ a, ind a * kernel P a b = ind b := by
      intro b
      have e : ∀ a, ind a * kernel P a b = kernel P a b - (if a = 0 then kernel P a b else 0) :=
        fun a => by by_cases ha : a = 0 <;> simp [ind, ha]
      simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sum_kernel_left]
      by_cases hb : b = 0
      · subst hb; simp [ind, hK00]
      · simp [ind, hb, hK0b b hb]
    have hHH : ∑ a, ∑ b, iH a * iH b * kernel P a b ≥ ((h : ℝ) - 1) * (2 / h) := by
      have : ∀ a, ∑ b, iH a * iH b * kernel P a b = iH a * ∑ b, iH b * kernel P a b := by
        intro a; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [this]
      calc ((h : ℝ) - 1) * (2 / h) = ∑ a, iH a * (2 / h) := by
            rw [← Finset.sum_mul, hiH]
        _ ≤ ∑ a, iH a * ∑ b, iH b * kernel P a b := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : a ∈ H
            · simp only [iH, ha, ite_true, one_mul]; exact hrowH a ha
            · simp [iH, ha]
    have hexp : ∀ a b, f a * f b * kernel P a b = iH a * iH b * kernel P a b
        - p * (iH a * (ind b * kernel P a b)) - p * (iH b * (ind a * kernel P a b))
        + p ^ 2 * (ind a * (ind b * kernel P a b)) := by
      intro a b; simp only [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a b => iH b * (ind a * kernel P a b))]
    simp_rw [← Finset.mul_sum, hrows, hcols]
    have e2 : ∑ a, iH a * ind a = (h : ℝ) - 1 := by
      rw [← hiH]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases ha : a ∈ H
        · simp [iH, ind, ha, hHsub a ha]
        · simp [iH, ha]
    have e3 : ∑ a, ind a * ind a = (h : ℝ) ^ 2 - 1 := by
      rw [← hind]
      exact Finset.sum_congr rfl fun a _ => by by_cases ha : a = 0 <;> simp [ind, ha]
    have : p ^ 2 * ((h : ℝ) ^ 2 - 1) = p * (h - 1) := by rw [sq, mul_assoc, hp]
    simp only [e2, e3] at *
    nlinarith
  -- Cauchy–Schwarz and the contraction.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ f g
  have hK := hc f f0 fsum
  have hnpos : 0 < ((h : ℝ) - 1) * (1 - p) := by
    have : p < 1 := by simp only [p]; rw [div_lt_one (by positivity)]; linarith
    have : (1 : ℝ) < h := by linarith
    nlinarith
  rw [hnorm] at hK hcs
  -- The ratio `⟨f, g⟩ / ‖f‖²` is at least `(h + 2) / N`.
  have hratio : ((h : ℝ) + 2) / (Fintype.card V : ℝ) * (((h : ℝ) - 1) * (1 - p)) ≤
      ∑ b, f b * g b := by
    refine le_trans (le_of_eq ?_) hpair
    rw [hN]; simp only [p]; field_simp; ring
  have hr0 : 0 ≤ ((h : ℝ) + 2) / (Fintype.card V : ℝ) := by positivity
  -- Square the ratio inequality and combine.
  have hsq : (((h : ℝ) + 2) / (Fintype.card V : ℝ)) ^ 2 * (((h : ℝ) - 1) * (1 - p)) ^ 2 ≤
      (∑ b, f b * g b) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hratio 2
  have : (((h : ℝ) + 2) / (Fintype.card V : ℝ)) ^ 2 * (((h : ℝ) - 1) * (1 - p)) ^ 2 ≤
      c * (((h : ℝ) - 1) * (1 - p)) ^ 2 := by
    calc _ ≤ (∑ b, f b * g b) ^ 2 := hsq
      _ ≤ (((h : ℝ) - 1) * (1 - p)) * ∑ b, g b ^ 2 := hcs
      _ ≤ (((h : ℝ) - 1) * (1 - p)) * (c * (((h : ℝ) - 1) * (1 - p))) := by
          gcongr
      _ = c * (((h : ℝ) - 1) * (1 - p)) ^ 2 := by ring
  exact le_of_mul_le_mul_right this (by positivity)

end KeyAlternating
