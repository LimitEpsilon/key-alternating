import KeyAlternating.DiffChain

/-!
# Crooked permutations satisfy condition (★)

This file proves condition (★) for each crooked permutation of a finite vector space over `𝔽₂`.
A permutation is crooked when, for each nonzero input difference, the set of output differences
is the complement of a linear hyperplane. `Gold.lean` applies the result to the Gold maps.

## Main definitions

* `chi`: the character `x ↦ (-1) ^ x` of `ZMod 2`, with values in `ℤ`.
* `Crooked`: the property of a permutation to be crooked.
* `Crooked.normal`: the linear form whose hyperplane belongs to an input difference.

## Main results

* `sum_chi`: the sum of `chi (φ b)` over all `b` is `N` for `φ = 0` and 0 otherwise.
* `Crooked.ddt_eq`: for a crooked permutation, each entry of the difference table at a nonzero
  input difference is 0 or 2.
* `Crooked.normal_injective`: distinct input differences have distinct hyperplanes.
* `Crooked.star`: each crooked permutation satisfies condition (★).
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

/-- The character `x ↦ (-1) ^ x` of `ZMod 2`, with values in `ℤ`. -/
def chi (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

/-- The character changes a sum into a product. -/
lemma chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  revert x y; decide

/-- The indicator of `x = 1` is `(1 - chi x) / 2`. -/
lemma two_mul_ite_eq_one (x : ZMod 2) : 2 * (if x = 1 then (1 : ℤ) else 0) = 1 - chi x := by
  revert x; decide

/-- An element of `ZMod 2` that is not 0 is 1. -/
lemma ZMod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x; decide

/-- An element of `ZMod 2` that is not 1 is 0. -/
lemma ZMod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  revert x; decide

section CharTwo

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- In a vector space over `𝔽₂`, each element is its own negative. -/
lemma two_add_self (x : W) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- In a vector space over `𝔽₂`, subtraction is addition. -/
lemma two_sub_eq_add (x y : W) : x - y = x + y := by
  rw [sub_eq_iff_eq_add, add_assoc, two_add_self, add_zero]

end CharTwo

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℤ)

/-- The sum of `chi (φ b)` over all `b` is `N` for `φ = 0`, and 0 for `φ ≠ 0`. -/
theorem sum_chi (φ : Module.Dual (ZMod 2) V) :
    ∑ b : V, chi (φ b) = if φ = 0 then N else 0 := by
  split_ifs with hφ
  · subst hφ; simp [chi]
  · obtain ⟨e, he⟩ : ∃ e, φ e ≠ 0 := by
      by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    have he1 : φ e = 1 := ZMod2_eq_one_of_ne_zero he
    -- Adding `e` to `b` changes the sign of each term.
    have h1 : ∑ b : V, chi (φ (b + e)) = ∑ b : V, chi (φ b) :=
      Equiv.sum_comp (Equiv.addRight e) (fun b => chi (φ b))
    have h2 : ∑ b : V, chi (φ (b + e)) = -∑ b : V, chi (φ b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_add, he1]
      generalize φ b = x
      revert x; decide
    linarith

/-- For `φ ≠ 0`, exactly half of all `b` satisfy `φ b = 1`. -/
theorem card_eq_one {φ : Module.Dual (ZMod 2) V} (hφ : φ ≠ 0) :
    2 * (#{b : V | φ b = 1} : ℤ) = N := by
  have := sum_chi φ
  rw [ite_eq_right hφ] at this
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, two_mul_ite_eq_one,
    Finset.sum_sub_distrib, this]
  simp

/-- For distinct nonzero `φ` and `ψ`, a quarter of all `b` satisfy both `φ b = 1` and
`ψ b = 1`. -/
theorem card_eq_one_and {φ ψ : Module.Dual (ZMod 2) V} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (hne : φ ≠ ψ) : 4 * (#{b : V | φ b = 1 ∧ ψ b = 1} : ℤ) = N := by
  have hs : φ + ψ ≠ 0 := by
    intro h
    apply hne
    rw [← sub_eq_zero, two_sub_eq_add, h]
  have h1 := sum_chi φ
  have h2 := sum_chi ψ
  have h3 := sum_chi (φ + ψ)
  rw [ite_eq_right hφ] at h1
  rw [ite_eq_right hψ] at h2
  rw [ite_eq_right hs] at h3
  have key : ∀ b : V, 4 * (if φ b = 1 ∧ ψ b = 1 then (1 : ℤ) else 0) =
      1 - chi (φ b) - chi (ψ b) + chi ((φ + ψ) b) := by
    intro b
    rw [LinearMap.add_apply, chi_add]
    generalize φ b = x
    generalize ψ b = y
    revert x y; decide
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, key, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h1, h2, h3]
  simp

/-- A permutation is crooked when the output differences of each nonzero input difference `a`
are the `b` with `φ b = 1`, for a linear form `φ`. That set is the complement of the
hyperplane `ker φ`. -/
def Crooked (P : Equiv.Perm V) : Prop :=
  ∀ a : V, a ≠ 0 → ∃ φ : Module.Dual (ZMod 2) V, ∀ b, (∃ u, P (u + a) - P u = b) ↔ φ b = 1

/-- Each row of the difference table has sum `N`. -/
lemma sum_ddt_right (P : Equiv.Perm V) (a : V) :
    ∑ b, ddt P a b = Fintype.card V := by
  simp only [ddt, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Each column of the difference table has sum `N`, as natural numbers. -/
lemma sum_ddt_left_nat (P : Equiv.Perm V) (b : V) :
    ∑ a, ddt P a b = Fintype.card V := by
  have := sum_ddt_left P b
  exact_mod_cast this

/-- If `u` gives the output difference `b`, then `u + a` gives it too. -/
lemma ddt_pair (P : Equiv.Perm V) {a b u : V} (h : P (u + a) - P u = b) :
    P (u + a + a) - P (u + a) = b := by
  rw [add_assoc, two_add_self, add_zero, two_sub_eq_add, add_comm, ← two_sub_eq_add, h]

namespace Crooked

variable {P : Equiv.Perm V} (hP : Crooked P)
include hP

/-- The linear form whose hyperplane belongs to the input difference `a`. Its value at `a = 0`
is arbitrary. -/
noncomputable def normal (a : V) : Module.Dual (ZMod 2) V :=
  if ha : a = 0 then 0 else Classical.choose (hP a ha)

/-- The output differences of a nonzero `a` are the `b` with `normal a b = 1`. -/
lemma normal_spec {a : V} (ha : a ≠ 0) (b : V) :
    (∃ u, P (u + a) - P u = b) ↔ normal hP a b = 1 := by
  rw [normal, dite_eq_right ha]
  exact Classical.choose_spec (hP a ha) b

/-- The linear form of a nonzero input difference is not 0. -/
lemma normal_ne_zero {a : V} (ha : a ≠ 0) : normal hP a ≠ 0 := by
  intro h
  have := (normal_spec hP ha (P (0 + a) - P 0)).mp ⟨0, rfl⟩
  simp [h] at this

/-- For a nonzero input difference, each entry of the difference table is 2 when
`normal a b = 1`, and 0 otherwise. -/
theorem ddt_eq {a : V} (ha : a ≠ 0) (b : V) :
    ddt P a b = if normal hP a b = 1 then 2 else 0 := by
  set S : Finset V := {b | normal hP a b = 1}
  -- Outside the set of output differences, the entry is 0.
  have hzero : ∀ b, b ∉ S → ddt P a b = 0 := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [ddt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun u _ hu => hb ((normal_spec hP ha b).mp ⟨u, hu⟩)
  -- Inside, the entry is at least 2, because `u` and `u + a` are two solutions.
  have htwo : ∀ b ∈ S, 2 ≤ ddt P a b := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨u, hu⟩ := (normal_spec hP ha b).mpr hb
    have hne : u ≠ u + a := by
      intro h; apply ha
      have := congrArg (· - u) h
      simpa using this.symm
    have hle : #({u, u + a} : Finset V) ≤ ddt P a b := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact hu
      · exact ddt_pair P hu
    rwa [Finset.card_pair hne] at hle
  -- The row sum is `N = 2 * #S`, so each entry inside is exactly 2.
  have hS : 2 * #S = Fintype.card V := by
    have := card_eq_one (normal_ne_zero hP ha)
    exact_mod_cast this
  have hsum : ∑ b ∈ S, ddt P a b = ∑ b ∈ S, 2 := by
    have hrow := sum_ddt_right P a
    rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (fun b hb => hzero b
      (Finset.mem_compl.mp hb)), add_zero] at hrow
    rw [hrow, Finset.sum_const, smul_eq_mul, ← hS, mul_comm]
  have heq := (Finset.sum_eq_sum_iff_of_le htwo).mp hsum.symm
  by_cases hb : normal hP a b = 1
  · rw [ite_eq_left hb]
    exact (heq b (by simp [S, hb])).symm
  · rw [ite_eq_right hb]
    exact hzero b (by simp [S, hb])

/-- Distinct nonzero input differences have distinct linear forms. The proof counts the column
sums of the difference table with the character `chi`. -/
theorem normal_injective {a a' : V} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : normal hP a = normal hP a') : a = a' := by
  classical
  set s : Finset V := univ.filter (· ≠ 0)
  set v := normal hP a
  -- For `b ≠ 0`, half of the nonzero `x` have `normal x b = 1`.
  have hcol : ∀ b : V, b ≠ 0 →
      2 * (∑ x ∈ s, if normal hP x b = 1 then (1 : ℤ) else 0) = N := by
    intro b hb
    have hc := sum_ddt_left_nat P b
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ≠ 0)] at hc
    have h0 : ∑ x ∈ univ.filter (fun x : V => ¬ x ≠ 0), ddt P x b = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      subst hx
      rw [ddt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu; apply hb; rw [← hu]; simp
    rw [h0, add_zero] at hc
    rw [Finset.mul_sum, ← hc, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [ddt_eq hP hx]
    split_ifs <;> simp
  -- The sum of `chi (normal x b)` over nonzero `x` is `N - 1` at `b = 0` and `-1` elsewhere.
  have hcard : (#s : ℤ) = N - 1 := by
    have : s = univ.erase 0 := by ext x; simp [s]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos]
    simp
  have hrow : ∀ b : V, ∑ x ∈ s, chi (normal hP x b) = -1 + (if b = 0 then N else 0) := by
    intro b
    by_cases hb : b = 0
    · subst hb; simp [chi, hcard]; ring
    · rw [ite_eq_right hb]
      have := hcol b hb
      have hsplit : ∀ x, chi (normal hP x b) =
          1 - 2 * (if normal hP x b = 1 then (1 : ℤ) else 0) := by
        intro x; rw [two_mul_ite_eq_one]; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, this]
      simp [hcard]
  -- The sum of `chi (v b) * chi (normal x b)` over `b` and nonzero `x`, in two ways.
  have hT1 : ∑ b : V, chi (v b) * ∑ x ∈ s, chi (normal hP x b) = N := by
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.sum_mul, sum_chi]
    have hv : v ≠ 0 := normal_ne_zero hP ha
    simp [hv, chi]
  have hT2 : ∑ b : V, chi (v b) * ∑ x ∈ s, chi (normal hP x b) =
      N * #{x ∈ s | normal hP x = v} := by
    simp_rw [Finset.mul_sum, ← chi_add, ← LinearMap.add_apply]
    rw [Finset.sum_comm]
    simp_rw [sum_chi]
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : v + normal hP x = 0 ↔ normal hP x = v := by
      rw [← two_sub_eq_add, sub_eq_zero, eq_comm]
    simp only [this]
    split_ifs <;> simp
  have hone : #{x ∈ s | normal hP x = v} = 1 := by
    have hN : (0 : ℤ) < N := by exact_mod_cast Fintype.card_pos
    have : N * (#{x ∈ s | normal hP x = v} : ℤ) = N * 1 := by rw [← hT2, hT1, mul_one]
    exact_mod_cast mul_left_cancel₀ hN.ne' this
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
  have hmem : ∀ y, y ≠ 0 → normal hP y = v → y = x := by
    intro y hy hyv
    have : y ∈ ({x} : Finset V) := by
      rw [← hx]; simp [s, hy, hyv]
    simpa using this
  rw [hmem a ha rfl, hmem a' ha' h.symm]

/-- Each crooked permutation satisfies condition (★). -/
theorem star : Star P := by
  intro a a' ha ha'
  have hcount : ∀ φ ψ : Module.Dual (ZMod 2) V, ∑ c, (if φ c = 1 then 2 else 0) *
      (if ψ c = 1 then 2 else 0) = 4 * #{c : V | φ c = 1 ∧ ψ c = 1} := by
    intro φ ψ
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp_all
  simp_rw [ddt_eq hP ha, ddt_eq hP ha', hcount]
  by_cases h : a = a'
  · subst h
    rw [ite_eq_left rfl]
    have := card_eq_one (normal_ne_zero hP ha)
    have hsame : #{c : V | normal hP a c = 1 ∧ normal hP a c = 1} =
        #{c : V | normal hP a c = 1} := by simp
    rw [hsame]
    have : 2 * #{c : V | normal hP a c = 1} = Fintype.card V := by
      exact_mod_cast this
    omega
  · rw [ite_eq_right h]
    have hne : normal hP a ≠ normal hP a' := fun e => h (normal_injective hP ha ha' e)
    have := card_eq_one_and (normal_ne_zero hP ha) (normal_ne_zero hP ha') hne
    have : 4 * #{c : V | normal hP a c = 1 ∧ normal hP a' c = 1} = Fintype.card V := by
      exact_mod_cast this
    omega

end Crooked

end KeyAlternating
