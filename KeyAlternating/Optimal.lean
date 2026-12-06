import KeyAlternating.Crooked
import KeyAlternating.Mixing

/-!
# Condition (★) gives the optimal one-step factor

This file compares the one-step factor of the difference chain for all permutations of a finite
vector space over `𝔽₂`. The one-step factor is the smallest `c` such that one step multiplies the
squared two-norm of each vector with sum 0 by `c` or less. No permutation has a smaller one-step
factor than a permutation with condition (★). `N` times the square root of the one-step factor
is the spectral uniformity of the difference table.

## Main definitions

* `gram`: the Gram matrix of the kernel.
* `Contracts`: one step of the difference chain multiplies the squared two-norm of each vector
  with sum 0 by `c` or less.

## Main results

* `one_div_le_of_contracts`: if one step contracts by `c`, then `1 / N ≤ c`.
* `contracts_of_star`: condition (★) gives the one-step factor `1 / N`.
* `star_of_contracts`: the one-step factor `1 / N` gives condition (★).
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℝ)

/-- The Gram matrix of the kernel: the sum over `b` of `kernel P a b * kernel P a' b`. -/
noncomputable def gram (P : Equiv.Perm V) (a a' : V) : ℝ :=
  ∑ b, kernel P a b * kernel P a' b

/-- One step of the difference chain multiplies the squared two-norm of each vector `h` with
`h 0 = 0` and sum 0 by `c` or less. -/
def Contracts (P : Equiv.Perm V) (c : ℝ) : Prop :=
  ∀ h : V → ℝ, h 0 = 0 → ∑ a, h a = 0 →
    ∑ b, (∑ a, h a * kernel P a b) ^ 2 ≤ c * ∑ a, h a ^ 2

/-- The squared norm after one step is the quadratic form of the Gram matrix. -/
lemma sum_sq_step (P : Equiv.Perm V) (h : V → ℝ) :
    ∑ b, (∑ a, h a * kernel P a b) ^ 2 = ∑ a, ∑ a', h a * h a' * gram P a a' := by
  simp_rw [gram, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring

/-- Each column of the kernel has sum 1. -/
lemma sum_kernel_left (P : Equiv.Perm V) (b : V) : ∑ a, kernel P a b = 1 := by
  simp_rw [kernel_eq, ← Finset.sum_div, sum_ddt_left]
  exact div_self (card_pos (G := V)).ne'

/-- The kernel from a nonzero difference never gives the difference 0. -/
lemma kernel_zero_right (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) : kernel P a 0 = 0 := by
  refine law_eq_zero_of_ne _ _ fun u h => ha ?_
  exact add_eq_left.mp (P.injective (sub_eq_zero.mp h))

/-- Each row of the Gram matrix has sum 1. -/
lemma sum_gram (P : Equiv.Perm V) (a : V) : ∑ a', gram P a a' = 1 := by
  simp_rw [gram]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_kernel_left, mul_one]
  exact sum_law _

/-- The Gram matrix is 0 at a nonzero row and the column 0. -/
lemma gram_zero_right (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) : gram P a 0 = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = 0
  · rw [hb, kernel_zero_right P ha, zero_mul]
  · have : kernel P 0 b = 0 := law_eq_zero_of_ne _ _ fun u h => hb (by simpa using h.symm)
    rw [this, mul_zero]

/-- Each row of the Gram matrix at a nonzero difference has sum 1 over the nonzero columns. -/
lemma sum_gram_nonzero (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) :
    ∑ a' ∈ univ.erase 0, gram P a a' = 1 := by
  rw [← sum_gram P a, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), gram_zero_right P ha,
    zero_add]

/-- No entry of the difference table at a nonzero input difference is 1. -/
lemma ddt_ne_one (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) (b : V) : ddt P a b ≠ 1 := by
  intro h1
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (show 0 < #({u | P (u + a) - P u = b} : Finset V) by unfold ddt at h1; omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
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
  rw [Finset.card_pair hne] at hle
  omega

/-- The diagonal of the Gram matrix at a nonzero difference is at least `2 / N`. The reason is
that no entry of the difference table is 1. -/
lemma two_div_le_gram (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) : 2 / N ≤ gram P a a := by
  have hpos := card_pos (G := V)
  have hsq : ∀ b, 2 * (ddt P a b : ℝ) ≤ (ddt P a b : ℝ) * ddt P a b := by
    intro b
    have h1 := ddt_ne_one P ha b
    rcases Nat.lt_or_ge (ddt P a b) 2 with h | h
    · interval_cases (ddt P a b) <;> simp_all
    · have : (2 : ℝ) ≤ ddt P a b := by exact_mod_cast h
      nlinarith
  have hrow : ∑ b, (ddt P a b : ℝ) = N := by exact_mod_cast sum_ddt_right P a
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ univ) => hsq b
  rw [← Finset.mul_sum, hrow] at hsum
  simp_rw [gram, kernel_eq, div_mul_div_comm, ← Finset.sum_div]
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-- For a distribution `μ` with `μ 0 = 0`, the squared two-norm of `μ - unifNZ` is
`coll μ - 1 / (N - 1)`. -/
lemma sum_sq_sub_unifNZ (μ : V → ℝ) (h0 : μ 0 = 0) (h1 : ∑ b, μ b = 1) (hN : (1 : ℝ) < N) :
    ∑ b, (μ b - unifNZ V b) ^ 2 = coll μ - 1 / (N - 1) := by
  have hN1 : N - 1 ≠ 0 := by linarith
  set ind : V → ℝ := fun b => if b = 0 then 0 else 1
  have hcard : ∑ b : V, ind b = N - 1 := by
    simp only [ind, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Nat.cast_sub Fintype.card_pos]
  have : ∀ b, (μ b - unifNZ V b) ^ 2 = μ b ^ 2 - 2 / (N - 1) * μ b + ind b / (N - 1) ^ 2 := by
    intro b; by_cases hb : b = 0
    · simp [hb, h0, unifNZ, ind]
    · simp only [unifNZ, hb, ite_false, ind]; field_simp; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, h1, coll, hcard]
  field_simp; ring

/-- **Lower bound.** If one step of the difference chain contracts by `c`, then `1 / N ≤ c`.
This holds for each permutation of a vector space over `𝔽₂` with `N ≥ 3`. The vector
`δ a - unifNZ` shows it. -/
theorem one_div_le_of_contracts (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ}
    (hc : Contracts P c) : 1 / N ≤ c := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨a, ha⟩ : ∃ a : V, a ≠ 0 := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [h x, h y]
    omega
  set δ : V → ℝ := fun b => if a = b then 1 else 0
  set h : V → ℝ := fun b => δ b - unifNZ V b
  have hδ0 : δ 0 = 0 := by simp [δ, ha]
  have hδ1 : ∑ b, δ b = 1 := by simp [δ]
  have hU1 : ∑ b, unifNZ V b = 1 := by
    have hN1 : N - 1 ≠ 0 := by linarith
    have : ∑ b : V, unifNZ V b = (N - 1) * (1 / (N - 1)) := by
      simp only [unifNZ, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul]
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [this]; field_simp
  have h0 : h 0 = 0 := by simp [h, hδ0, unifNZ]
  have hsum : ∑ b, h b = 0 := by simp [h, Finset.sum_sub_distrib, hδ1, hU1]
  -- One step takes `h` to `kernel P a - unifNZ`, because `unifNZ` is stationary.
  have hstep : ∀ b, ∑ x, h x * kernel P x b = kernel P a b - unifNZ V b := by
    intro b
    simp only [h, sub_mul, Finset.sum_sub_distrib, unifNZ_stationary]
    simp [δ]
  have hK := hc h h0 hsum
  simp_rw [hstep] at hK
  have hN1 : (1 : ℝ) < N := by linarith
  rw [sum_sq_sub_unifNZ (kernel P a) (kernel_zero_right P ha) (sum_law _) hN1] at hK
  have hnorm : ∑ b, h b ^ 2 = 1 - 1 / (N - 1) := by
    have := sum_sq_sub_unifNZ δ hδ0 hδ1 hN1
    simp only [h]
    rw [this]
    simp [coll, δ, apply_ite (· ^ 2 : ℝ → ℝ)]
  rw [hnorm] at hK
  have hg := two_div_le_gram P ha
  have hcoll : coll (kernel P a) = gram P a a := by simp [coll, gram, sq]
  rw [hcoll] at hK
  -- Now `2 / N - 1 / (N - 1) ≤ gram - 1 / (N - 1) ≤ c * (1 - 1 / (N - 1))`.
  have hpos : (0 : ℝ) < 1 - 1 / (N - 1) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have key : 1 / N * (1 - 1 / (N - 1)) = 2 / N - 1 / (N - 1) := by
    field_simp; ring
  have : 1 / N * (1 - 1 / (N - 1)) ≤ c * (1 - 1 / (N - 1)) := by linarith
  exact le_of_mul_le_mul_right this hpos

/-- Condition (★) fixes the Gram matrix on the nonzero differences: it is `(I + J) / N`. -/
lemma gram_eq_of_star (P : Equiv.Perm V) (hP : Star P) {a a' : V} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    gram P a a' = 1 / N + 1 / N * (if a = a' then 1 else 0) := by
  have hpos := card_pos (G := V)
  have hle : ∀ x ∈ univ.erase (0 : V),
      gram P a x ≤ 1 / N + 1 / N * (if a = x then 1 else 0) := fun x hx =>
    kernel_gram P hP a x ha (Finset.ne_of_mem_erase hx)
  have hsums : ∑ x ∈ univ.erase (0 : V), gram P a x =
      ∑ x ∈ univ.erase (0 : V), (1 / N + 1 / N * (if a = x then 1 else 0)) := by
    rw [sum_gram_nonzero P ha, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos]
    field_simp; ring
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsums a' (Finset.mem_erase.mpr ⟨ha', mem_univ _⟩)

/-- Condition (★) gives the one-step factor `1 / N`. -/
theorem contracts_of_star (P : Equiv.Perm V) (hP : Star P) : Contracts P (1 / N) := by
  intro h h0 hsum
  rw [sum_sq_step]
  have hterm : ∀ a a', h a * h a' * gram P a a' =
      h a * h a' * (1 / N + 1 / N * (if a = a' then 1 else 0)) := by
    intro a a'
    by_cases ha : a = 0
    · simp [ha, h0]
    by_cases ha' : a' = 0
    · simp [ha', h0]
    rw [gram_eq_of_star P hP ha ha']
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∑ a, ∑ a', h a * h a' * (1 / N) = 0 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]; simp
  rw [h1, zero_add, Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun a _ => by ring)

/-- The one-step factor `1 / N` gives condition (★). The vectors `δ a - δ a'` give a lower bound on
the entries of the Gram matrix off the diagonal. The row sums then fix every entry. -/
theorem star_of_contracts (P : Equiv.Perm V) (hc : Contracts P (1 / N)) : Star P := by
  have hpos := card_pos (G := V)
  -- The Gram matrix off the diagonal is at least `1 / N`.
  have hoff : ∀ a a' : V, a ≠ 0 → a' ≠ 0 → a ≠ a' → 1 / N ≤ gram P a a' := by
    intro a a' ha ha' hne
    set h : V → ℝ := fun b => (if a = b then 1 else 0) - (if a' = b then 1 else 0)
    have h0 : h 0 = 0 := by simp [h, ha, ha']
    have hsum : ∑ b, h b = 0 := by simp [h, Finset.sum_sub_distrib]
    have hK := hc h h0 hsum
    rw [sum_sq_step] at hK
    have hq : ∑ x, ∑ x', h x * h x' * gram P x x' =
        gram P a a - gram P a a' - gram P a' a + gram P a' a' := by
      simp only [h, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    have hn : ∑ x, h x ^ 2 = 2 := by
      have : ∀ x, h x ^ 2 = (if a = x then 1 else 0) + (if a' = x then 1 else 0) := by
        intro x
        by_cases hx : a = x <;> by_cases hx' : a' = x <;> simp_all [h]
      simp_rw [this, Finset.sum_add_distrib]
      simp; norm_num
    have hsymm : gram P a' a = gram P a a' := by
      simp only [gram]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hq, hn, hsymm] at hK
    have := two_div_le_gram P ha
    have := two_div_le_gram P ha'
    have : 2 / N = 2 * (1 / N) := by ring
    linarith
  intro a a' ha ha'
  -- The row sums force equality everywhere.
  have hrow := sum_gram_nonzero P ha
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)] at hrow
  have hlow : ∑ x ∈ (univ.erase (0 : V)).erase a, (1 / N) ≤
      ∑ x ∈ (univ.erase (0 : V)).erase a, gram P a x := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hx0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxa := Finset.ne_of_mem_erase hx
    exact hoff a x ha hx0 (Ne.symm hxa)
  have hcard : (#((univ.erase (0 : V)).erase a) : ℝ) = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨0, a, Ne.symm ha⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlow
  have hdiag := two_div_le_gram P ha
  -- The diagonal entry is exactly `2 / N`, and each other entry is exactly `1 / N`.
  have hdiag_eq : gram P a a ≤ 2 / N := by
    have : (N - 2) * (1 / N) = 1 - 2 / N := by field_simp
    linarith
  have hreal : N ^ 2 * gram P a a' ≤ N * (if a = a' then 2 else 1) := by
    by_cases h : a = a'
    · subst h
      rw [ite_eq_left rfl]
      have : N ^ 2 * gram P a a ≤ N ^ 2 * (2 / N) := by gcongr
      calc N ^ 2 * gram P a a ≤ N ^ 2 * (2 / N) := this
        _ = N * 2 := by field_simp
    · rw [ite_eq_right h]
      -- An entry above `1 / N` would make the row sum exceed 1.
      have hx : a' ∈ (univ.erase (0 : V)).erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_erase.mpr ⟨ha', Finset.mem_univ _⟩⟩
      have hsplit := Finset.add_sum_erase _ (fun x => gram P a x) hx
      have hrest : ∑ x ∈ ((univ.erase (0 : V)).erase a).erase a', (1 / N) ≤
          ∑ x ∈ ((univ.erase (0 : V)).erase a).erase a', gram P a x := by
        refine Finset.sum_le_sum fun x hx' => ?_
        have hxa' := Finset.mem_of_mem_erase hx'
        exact hoff a x ha (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxa'))
          (Ne.symm (Finset.ne_of_mem_erase hxa'))
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, Nat.cast_sub
        (Finset.card_pos.mpr ⟨a', hx⟩), hcard, Nat.cast_one] at hrest
      have hle : gram P a a' ≤ 1 / N := by
        have : (N - 2 - 1) * (1 / N) + 2 / N + 1 / N = 1 := by field_simp; ring
        linarith
      calc N ^ 2 * gram P a a' ≤ N ^ 2 * (1 / N) := by gcongr
        _ = N * 1 := by field_simp
  have hgram : N ^ 2 * gram P a a' = ∑ c, (ddt P a c : ℝ) * ddt P a' c := by
    simp_rw [gram, kernel_eq, div_mul_div_comm, ← Finset.sum_div]
    field_simp
  rw [hgram] at hreal
  have : ((∑ c, ddt P a c * ddt P a' c : ℕ) : ℝ) ≤
      ((Fintype.card V * (if a = a' then 2 else 1) : ℕ) : ℝ) := by
    push_cast; split_ifs at hreal ⊢ <;> simpa using hreal
  exact_mod_cast this

/-- The one-step factor `1 / N` holds exactly under condition (★). -/
theorem contracts_iff_star (P : Equiv.Perm V) : Contracts P (1 / N) ↔ Star P :=
  ⟨star_of_contracts P, contracts_of_star P⟩

end KeyAlternating
