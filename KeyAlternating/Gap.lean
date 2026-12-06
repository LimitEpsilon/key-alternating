import KeyAlternating.Optimal

/-!
# The optimum of condition (★) is isolated

This file shows that a permutation without condition (★) has a strictly larger one-step factor.
It also computes the excess of the difference chain exactly under condition (★). The comparison
in `Reversal.lean` uses both results.

## Main definitions

* `APN`: each entry of the difference table at a nonzero input difference is at most 2.

## Main results

* `even_ddt`: each entry of the difference table at a nonzero input difference is even.
* `contracts_iff_delta`: one step contracts by `c` exactly when the deviation `Δ = G - N * (I + J)`
  of the Gram matrix satisfies `⟪h, Δ h⟫ ≤ (N ^ 2 * c - N) * ‖h‖ ^ 2` on vectors with sum 0.
* `proj`, `quad_proj`: the projection onto the vectors with sum 0 keeps the quadratic form of `Δ`.
* `le_of_ddt_four`: an entry 4 in the difference table gives the one-step factor
  `(N + 4 + 4 * N / (N - 2)) / N ^ 2` or more.
* `gap`: for `4 ∣ N`, a permutation without condition (★) has a one-step factor of at least
  `(N + 4 * √2) / N ^ 2`.
* `excess_eq_of_star`: under condition (★), the excess after `r` steps is exactly
  `(N - 2) / N ^ r` from each nonzero start.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℝ)

/-- A permutation is APN when each entry of its difference table at a nonzero input difference
is at most 2. -/
def APN (P : Equiv.Perm V) : Prop := ∀ a : V, a ≠ 0 → ∀ b, ddt P a b ≤ 2

/-- Each entry of the difference table at a nonzero input difference is even. The map
`u ↦ u + a` pairs the solutions and has no fixed point. -/
lemma even_ddt (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) (b : V) : Even (ddt P a b) := by
  have h : (ddt P a b : ZMod 2) = 0 := by
    rw [ddt, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun u _ => u + a) ?_ ?_ ?_ ?_
    · intro u _; simp only [Nat.cast_one]; decide
    · intro u _ _ h; apply ha
      have := congrArg (· - u) h
      simpa using this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ddt_pair P hu
    · intro u _
      rw [add_assoc, two_add_self, add_zero]
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-- The Gram matrix is symmetric. -/
lemma gram_comm (P : Equiv.Perm V) (a a' : V) : gram P a a' = gram P a' a := by
  simp only [gram]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The Gram matrix in terms of the difference table. -/
lemma gram_eq_ddt (P : Equiv.Perm V) (a a' : V) :
    gram P a a' = (∑ b, (ddt P a b : ℝ) * ddt P a' b) / N ^ 2 := by
  simp_rw [gram, kernel_eq, div_mul_div_comm, ← Finset.sum_div, sq]

/-- A test with `δ a - unifNZ`: if one step contracts by `c`, then
`gram a a - 1 / (N - 1) ≤ c * (1 - 1 / (N - 1))`. -/
lemma gram_diag_le (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    {a : V} (ha : a ≠ 0) : gram P a a - 1 / (N - 1) ≤ c * (1 - 1 / (N - 1)) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < N := by linarith
  set δ : V → ℝ := fun b => if a = b then 1 else 0
  set h : V → ℝ := fun b => δ b - unifNZ V b
  have hδ0 : δ 0 = 0 := by simp [δ, ha]
  have hδ1 : ∑ b, δ b = 1 := by simp [δ]
  have hU1 : ∑ b, unifNZ V b = 1 := by
    have hN1' : N - 1 ≠ 0 := by linarith
    have : ∑ b : V, unifNZ V b = (N - 1) * (1 / (N - 1)) := by
      simp only [unifNZ, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul]
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [this]; field_simp
  have h0 : h 0 = 0 := by simp [h, hδ0, unifNZ]
  have hsum : ∑ b, h b = 0 := by simp [h, Finset.sum_sub_distrib, hδ1, hU1]
  have hstep : ∀ b, ∑ x, h x * kernel P x b = kernel P a b - unifNZ V b := by
    intro b
    simp only [h, sub_mul, Finset.sum_sub_distrib, unifNZ_stationary]
    simp [δ]
  have hK := hc h h0 hsum
  simp_rw [hstep] at hK
  rw [sum_sq_sub_unifNZ (kernel P a) (kernel_zero_right P ha) (sum_law _) hN1] at hK
  have hnorm : ∑ b, h b ^ 2 = 1 - 1 / (N - 1) := by
    have := sum_sq_sub_unifNZ δ hδ0 hδ1 hN1
    simp only [h]
    rw [this]
    simp [coll, δ, apply_ite (· ^ 2 : ℝ → ℝ)]
  rw [hnorm] at hK
  have hcoll : coll (kernel P a) = gram P a a := by simp [coll, gram, sq]
  rwa [hcoll] at hK

/-- If some entry of the row `a` is at least 4, then `gram a a ≥ (2 N + 8) / N ^ 2`. -/
lemma gram_diag_ge_of_four (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) {b₀ : V}
    (hb₀ : 4 ≤ ddt P a b₀) : (2 * N + 8) / N ^ 2 ≤ gram P a a := by
  have hpos := card_pos (G := V)
  have hsq : ∀ b, 2 * (ddt P a b : ℝ) ≤ (ddt P a b : ℝ) * ddt P a b := by
    intro b
    have h1 := ddt_ne_one P ha b
    rcases Nat.lt_or_ge (ddt P a b) 2 with h | h
    · interval_cases (ddt P a b) <;> simp_all
    · have : (2 : ℝ) ≤ ddt P a b := by exact_mod_cast h
      nlinarith
  have h4 : 2 * (ddt P a b₀ : ℝ) + 8 ≤ (ddt P a b₀ : ℝ) * ddt P a b₀ := by
    have : (4 : ℝ) ≤ ddt P a b₀ := by exact_mod_cast hb₀
    nlinarith
  have hrow : ∑ b, (ddt P a b : ℝ) = N := by exact_mod_cast sum_ddt_right P a
  have hsum : ∑ b, 2 * (ddt P a b : ℝ) + 8 ≤ ∑ b, (ddt P a b : ℝ) * ddt P a b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
      ← Finset.add_sum_erase _ (fun b => (ddt P a b : ℝ) * ddt P a b) (Finset.mem_univ b₀)]
    have := Finset.sum_le_sum fun b (_ : b ∈ univ.erase b₀) => hsq b
    linarith
  rw [← Finset.mul_sum, hrow] at hsum
  rw [gram_eq_ddt, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For an APN permutation, the diagonal of the Gram matrix at a nonzero difference is
exactly `2 / N`. -/
lemma gram_diag_of_apn (P : Equiv.Perm V) (hP : APN P) {a : V} (ha : a ≠ 0) :
    gram P a a = 2 / N := by
  have hpos := card_pos (G := V)
  have hsq : ∀ b, (ddt P a b : ℝ) * ddt P a b = 2 * ddt P a b := by
    intro b
    have h1 := ddt_ne_one P ha b
    have h2 := hP a ha b
    interval_cases (ddt P a b) <;> simp_all
  have hrow : ∑ b, (ddt P a b : ℝ) = N := by exact_mod_cast sum_ddt_right P a
  rw [gram_eq_ddt]
  simp_rw [hsq, ← Finset.mul_sum, hrow]
  field_simp

/-- **One entry 4.** If some entry of the row `a` is at least 4, then each one-step factor is at
least `(N + 4 + 4 * N / (N - 2)) / N ^ 2`, for `N ≥ 3`. -/
theorem le_of_ddt_four (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    {a b : V} (ha : a ≠ 0) (hb : 4 ≤ ddt P a b) : (N + 4 + 4 * N / (N - 2)) / N ^ 2 ≤ c := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := gram_diag_le P hN hc ha
  have h2 := gram_diag_ge_of_four P ha hb
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hN2 : (0 : ℝ) < N - 2 := by linarith
  have h3 : (2 * N + 8) / N ^ 2 - 1 / (N - 1) ≤ c * (1 - 1 / (N - 1)) := by linarith
  have e1 : 1 - 1 / (N - 1) = (N - 2) / (N - 1) := by field_simp; ring
  have e2 : (2 * N + 8) / N ^ 2 - 1 / (N - 1) =
      (N + 4 + 4 * N / (N - 2)) / N ^ 2 * ((N - 2) / (N - 1)) := by
    field_simp; ring
  rw [e1, e2] at h3
  exact le_of_mul_le_mul_right h3 (by positivity)

/-! ### The deviation `Δ` of the Gram matrix from condition (★) -/

/-- The deviation `Δ = G - N * (I + J)` of the integer Gram matrix `G = D * Dᵀ` from
condition (★). -/
def delta (P : Equiv.Perm V) (a a' : V) : ℤ :=
  ∑ b, (ddt P a b : ℤ) * ddt P a' b - Fintype.card V * (if a = a' then 2 else 1)

lemma delta_eq (P : Equiv.Perm V) (a a' : V) :
    (delta P a a' : ℝ) = N ^ 2 * gram P a a' - N * (if a = a' then 2 else 1) := by
  have hpos := card_pos (G := V)
  rw [gram_eq_ddt, mul_div_cancel₀ _ (by positivity)]
  simp only [delta]
  push_cast
  split_ifs <;> ring

lemma delta_comm (P : Equiv.Perm V) (a a' : V) : delta P a a' = delta P a' a := by
  simp only [delta, mul_comm, eq_comm]

/-- Each row of `Δ` at a nonzero difference has sum 0 over the nonzero columns. -/
lemma sum_delta (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) :
    ∑ a' ∈ univ.erase 0, delta P a a' = 0 := by
  have hreal : ∑ a' ∈ univ.erase 0, (delta P a a' : ℝ) = 0 := by
    have hite : ∑ a' ∈ univ.erase (0 : V), (if a = a' then (2 : ℝ) else 1) = N := by
      have : ∀ a' : V, (if a = a' then (2 : ℝ) else 1) = 1 + (if a = a' then 1 else 0) := by
        intro a'; split_ifs <;> norm_num
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_erase, ne_eq, ha,
        not_false_eq_true, Finset.mem_univ, and_true, ite_true, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    simp_rw [delta_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gram_nonzero P ha, hite]
    ring
  exact_mod_cast hreal

/-- The entries of `Δ` at nonzero differences are multiples of 4, for `4 ∣ N`. -/
lemma four_dvd_delta (P : Equiv.Perm V) (h4 : 4 ∣ Fintype.card V) {a a' : V} (ha : a ≠ 0)
    (ha' : a' ≠ 0) : 4 ∣ delta P a a' := by
  refine dvd_sub (Finset.dvd_sum fun b _ => ?_) (dvd_mul_of_dvd_left (by exact_mod_cast h4) _)
  obtain ⟨x, hx⟩ := even_ddt P ha b
  obtain ⟨y, hy⟩ := even_ddt P ha' b
  exact ⟨x * y, by rw [hx, hy]; push_cast; ring⟩

/-- For an APN permutation, the diagonal of `Δ` at nonzero differences is 0. -/
lemma delta_diag_of_apn (P : Equiv.Perm V) (hP : APN P) {a : V} (ha : a ≠ 0) :
    delta P a a = 0 := by
  have hpos := card_pos (G := V)
  have h : (delta P a a : ℝ) = 0 := by
    rw [delta_eq, gram_diag_of_apn P hP ha, ite_eq_left rfl]
    field_simp; ring
  exact_mod_cast h

/-- Without condition (★), some entry of `Δ` at nonzero differences is positive. -/
lemma exists_delta_pos (P : Equiv.Perm V) (hns : ¬ Star P) :
    ∃ a a', a ≠ 0 ∧ a' ≠ 0 ∧ 0 < delta P a a' := by
  simp only [Star, not_forall, not_le] at hns
  obtain ⟨a, a', ha, ha', hgt⟩ := hns
  refine ⟨a, a', ha, ha', ?_⟩
  have : ((Fintype.card V * (if a = a' then 2 else 1) : ℕ) : ℤ) <
      ((∑ c, ddt P a c * ddt P a' c : ℕ) : ℤ) := by exact_mod_cast hgt
  simp only [delta]
  push_cast at this
  split_ifs at this ⊢ <;> linarith

/-- **One step through `Δ`.** For `h` with `h 0 = 0` and sum 0,
`N ^ 2 * ‖h M‖ ^ 2 = N * ‖h‖ ^ 2 + ⟪h, Δ h⟫`. -/
theorem sum_sq_step_delta (P : Equiv.Perm V) (h : V → ℝ) (_h0 : h 0 = 0) (hs : ∑ a, h a = 0) :
    N ^ 2 * ∑ b, (∑ a, h a * kernel P a b) ^ 2 =
      N * ∑ a, h a ^ 2 + ∑ a, ∑ a', h a * h a' * delta P a a' := by
  have hterm : ∀ a a', N ^ 2 * (h a * h a' * gram P a a') =
      h a * h a' * delta P a a' + N * (h a * h a') + N * (if a = a' then h a * h a' else 0) := by
    intro a a'
    rw [delta_eq]
    split_ifs <;> ring
  rw [sum_sq_step, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, hs, zero_mul, mul_zero, add_zero, sq]
  ring

/-- **The one-step factor through `Δ`.** One step contracts by `c` exactly when
`⟪h, Δ h⟫ ≤ (N ^ 2 * c - N) * ‖h‖ ^ 2` for each `h` with `h 0 = 0` and sum 0. So
`N ^ 2 * σ ^ 2 = N + λ`, where `λ` is the largest eigenvalue of `Δ` on these vectors. -/
theorem contracts_iff_delta (P : Equiv.Perm V) (c : ℝ) :
    Contracts P c ↔ ∀ h : V → ℝ, h 0 = 0 → ∑ a, h a = 0 →
      ∑ a, ∑ a', h a * h a' * delta P a a' ≤ (N ^ 2 * c - N) * ∑ a, h a ^ 2 := by
  have hpos := card_pos (G := V)
  constructor
  · intro hc h h0 hs
    have e := sum_sq_step_delta P h h0 hs
    have := hc h h0 hs
    nlinarith
  · intro hd h h0 hs
    have e := sum_sq_step_delta P h h0 hs
    have := hd h h0 hs
    have h2 : 0 < N ^ 2 := by positivity
    rw [← mul_le_mul_iff_of_pos_left h2]
    nlinarith

/-! ### The projection onto the vectors with sum 0 -/

local notation "E" => Finset.erase (Finset.univ : Finset V) 0

/-- The projection of `x` onto the vectors with sum 0 and the value 0 at 0. -/
noncomputable def proj (x : V → ℝ) (y : V) : ℝ :=
  if y = 0 then 0 else x y - (∑ a ∈ E, x a) / (N - 1)

/-- A sum over all differences of a function with the value 0 at 0 is a sum over `E`. -/
lemma sum_eq_sum_erase {f : V → ℝ} (h0 : f 0 = 0) : ∑ a, f a = ∑ a ∈ E, f a :=
  (Finset.sum_erase _ h0).symm

lemma card_erase_zero : ((E).card : ℝ) = N - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

lemma proj_zero (x : V → ℝ) : proj x 0 = 0 := by simp [proj]

lemma sum_proj (hN : 2 ≤ Fintype.card V) (x : V → ℝ) : ∑ y, proj x y = 0 := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [sum_eq_sum_erase (proj_zero x)]
  rw [Finset.sum_congr rfl fun y hy => by rw [proj, ite_eq_right (Finset.ne_of_mem_erase hy)]]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_erase_zero]
  field_simp; ring

/-- The squared norm of the projection. -/
lemma sum_sq_proj (hN : 2 ≤ Fintype.card V) (x : V → ℝ) :
    ∑ y, proj x y ^ 2 = ∑ a ∈ E, x a ^ 2 - (∑ a ∈ E, x a) ^ 2 / (N - 1) := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [sum_eq_sum_erase (f := fun y => proj x y ^ 2) (by simp [proj_zero])]
  set m := (∑ a ∈ E, x a) / (N - 1)
  have e : ∀ y ∈ E, proj x y ^ 2 = x y ^ 2 - 2 * m * x y + m ^ 2 := by
    intro y hy; rw [proj, ite_eq_right (Finset.ne_of_mem_erase hy)]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, card_erase_zero]
  simp only [m]; field_simp; ring

/-- The rows of `Δ` have sum 0 over `E`, also as real numbers. -/
lemma sum_delta_real (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) :
    ∑ a' ∈ E, (delta P a a' : ℝ) = 0 := by
  exact_mod_cast sum_delta P ha

/-- The quadratic form of `Δ` at the projection is its quadratic form on `E`. -/
lemma quad_proj (P : Equiv.Perm V) (x : V → ℝ) :
    ∑ a, ∑ a', proj x a * proj x a' * (delta P a a' : ℝ) =
      ∑ a ∈ E, ∑ a' ∈ E, x a * x a' * (delta P a a' : ℝ) := by
  set m := (∑ a ∈ E, x a) / (N - 1)
  have hp : ∀ y ∈ E, proj x y = x y - m := fun y hy => by
    rw [proj, ite_eq_right (Finset.ne_of_mem_erase hy)]
  -- `r a` is the row `a` of `Δ` against `x`. The constant `m` adds nothing to it.
  set r : V → ℝ := fun a => ∑ a' ∈ E, x a' * (delta P a a' : ℝ)
  have hr : ∀ a ∈ E, ∑ a' ∈ E, proj x a' * (delta P a a' : ℝ) = r a := by
    intro a ha
    have e : ∀ a' ∈ E, proj x a' * (delta P a a' : ℝ) =
        x a' * (delta P a a' : ℝ) - m * (delta P a a' : ℝ) := fun a' ha' => by
      rw [hp a' ha']; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_delta_real P (Finset.ne_of_mem_erase ha), mul_zero, sub_zero]
  have hsr : ∑ a ∈ E, r a = 0 := by
    simp only [r]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a' ha' => ?_
    rw [← Finset.mul_sum]
    have : ∑ a ∈ E, (delta P a a' : ℝ) = 0 := by
      rw [← sum_delta_real P (Finset.ne_of_mem_erase ha')]
      exact Finset.sum_congr rfl fun a _ => by rw [delta_comm]
    rw [this, mul_zero]
  have lhs : ∑ a, ∑ a', proj x a * proj x a' * (delta P a a' : ℝ) =
      ∑ a ∈ E, (x a - m) * r a := by
    rw [sum_eq_sum_erase (f := fun a => ∑ a', proj x a * proj x a' * (delta P a a' : ℝ))
      (by simp [proj_zero])]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [sum_eq_sum_erase (f := fun a' => proj x a * proj x a' * (delta P a a' : ℝ))
      (by simp [proj_zero]), ← hr a ha, Finset.mul_sum, hp a ha]
    exact Finset.sum_congr rfl fun a' _ => by ring
  have rhs : ∑ a ∈ E, ∑ a' ∈ E, x a * x a' * (delta P a a' : ℝ) = ∑ a ∈ E, x a * r a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ => by ring
  rw [lhs, rhs]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsr, mul_zero, sub_zero]

/-- **Test vectors through `Δ`.** If one step contracts by `c`, then
`⟪x, Δ x⟫ ≤ (N ^ 2 * c - N) * ‖x‖ ^ 2` for each `x` with `x 0 = 0`, for `N ≥ 3`. The sum of `x`
need not be 0: test with the projection of `x`. -/
theorem delta_test (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    (x : V → ℝ) (hx0 : x 0 = 0) :
    ∑ a, ∑ a', x a * x a' * delta P a a' ≤ (N ^ 2 * c - N) * ∑ a, x a ^ 2 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ N ^ 2 * c - N := by
    have h1 := one_div_le_of_contracts P hN hc
    rw [div_le_iff₀ (by linarith)] at h1
    nlinarith
  have h := ((contracts_iff_delta P c).mp hc) (proj x) (proj_zero x) (sum_proj (by omega) x)
  rw [quad_proj, sum_sq_proj (by omega)] at h
  have hQ : ∑ a ∈ E, ∑ a' ∈ E, x a * x a' * (delta P a a' : ℝ) =
      ∑ a, ∑ a', x a * x a' * (delta P a a' : ℝ) := by
    rw [sum_eq_sum_erase (f := fun a => ∑ a', x a * x a' * (delta P a a' : ℝ)) (by simp [hx0])]
    exact Finset.sum_congr rfl fun a _ => (sum_eq_sum_erase (by simp [hx0])).symm
  have hS : ∑ a ∈ E, x a ^ 2 = ∑ a, x a ^ 2 := (sum_eq_sum_erase (by simp [hx0])).symm
  rw [hQ, hS] at h
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have : 0 ≤ (∑ a ∈ E, x a) ^ 2 / (N - 1) := by positivity
  nlinarith

/-- The vector with the values `α, β, γ` at `p, q, s`. -/
def tri (p q s : V) (α β γ : ℝ) (y : V) : ℝ :=
  α * (if y = p then 1 else 0) + β * (if y = q then 1 else 0) + γ * (if y = s then 1 else 0)

/-- The quadratic form of a matrix `D` at `tri p q s α β γ`. -/
lemma quad_tri (D : V → V → ℝ) (p q s : V) (α β γ : ℝ) :
    ∑ a, ∑ a', tri p q s α β γ a * tri p q s α β γ a' * D a a' =
      α ^ 2 * D p p + β ^ 2 * D q q + γ ^ 2 * D s s + α * β * (D p q + D q p)
        + α * γ * (D p s + D s p) + β * γ * (D q s + D s q) := by
  simp only [tri, add_mul, mul_add, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The squared norm of `tri p q s α β γ` for distinct `p, q, s`. -/
lemma norm_tri {p q s : V} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (α β γ : ℝ) :
    ∑ a, tri p q s α β γ a ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 := by
  have e : ∑ a, tri p q s α β γ a ^ 2 = ∑ a, ∑ a', tri p q s α β γ a * tri p q s α β γ a' *
      (if a = a' then 1 else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [sq]
  rw [e, quad_tri]
  simp [hpq, hps, hqs, Ne.symm hpq, Ne.symm hps, Ne.symm hqs]

/-- A sign rule for the values -1, 0 and 1: if `x * y * z < 0` with `x, y ≠ 0`, then
`z = - (x * y)`. -/
lemma sign_rule (x y z : ℤ) (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x * y * z < 0) :
    z = -(x * y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

/-- **Gap.** Let `4 ∣ N` and `N ≥ 4`. If the permutation does not satisfy condition (★), then
each one-step factor is at least `(N + 4 * √2) / N ^ 2`. -/
theorem gap (P : Equiv.Perm V) (h4 : 4 ∣ Fintype.card V) (hN : 4 ≤ Fintype.card V)
    (hns : ¬ Star P) {c : ℝ} (hc : Contracts P c) : (N + 4 * Real.sqrt 2) / N ^ 2 ≤ c := by
  have hpos := card_pos (G := V)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hslt : Real.sqrt 2 < 2 := by nlinarith
  by_cases hapn : APN P
  swap
  · -- A permutation that is not APN has an entry of at least 4.
    simp only [APN, not_forall, not_le] at hapn
    obtain ⟨a, ha, b₀, hb₀⟩ := hapn
    have h4' : 4 ≤ ddt P a b₀ := by
      obtain ⟨x, hx⟩ := even_ddt P ha b₀
      omega
    refine le_trans ?_ (le_of_ddt_four P (by omega) hc ha h4')
    have : 4 ≤ 4 * N / (N - 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- An APN permutation: assume a smaller factor and find a contradiction in `Δ = 4 * e`.
  by_contra hlt
  push Not at hlt
  set L := N ^ 2 * c - N
  have hL : L < 4 * Real.sqrt 2 := by
    have := (lt_div_iff₀ (by positivity)).mp hlt
    simp only [L]; nlinarith
  set e : V → V → ℤ := fun a a' => delta P a a' / 4
  have hD : ∀ a a', a ≠ 0 → a' ≠ 0 → (delta P a a' : ℝ) = 4 * e a a' := by
    intro a a' ha ha'
    have := (Int.mul_ediv_cancel' (four_dvd_delta P h4 ha ha')).symm
    simp only [e]; exact_mod_cast this
  have hcomm : ∀ a a', e a a' = e a' a := by intro a a'; simp only [e, delta_comm]
  have hdiag : ∀ a, a ≠ 0 → e a a = 0 := by
    intro a ha; simp [e, delta_diag_of_apn P hapn ha]
  -- The test with `tri p q s α β γ`, for distinct nonzero `p, q` and `s ≠ 0` or `γ = 0`.
  have htest : ∀ p q s : V, ∀ α β γ : ℝ, p ≠ 0 → q ≠ 0 → p ≠ q → p ≠ s → q ≠ s →
      (s = 0 → γ = 0) →
      α ^ 2 * delta P p p + β ^ 2 * delta P q q + γ ^ 2 * delta P s s
        + 2 * α * β * delta P p q + 2 * α * γ * delta P p s + 2 * β * γ * delta P q s
        ≤ L * (α ^ 2 + β ^ 2 + γ ^ 2) := by
    intro p q s α β γ hp hq hpq hps hqs hs
    have hx0 : tri p q s α β γ 0 = 0 := by
      by_cases hs0 : s = 0
      · simp [tri, Ne.symm hp, Ne.symm hq, hs hs0]
      · simp [tri, Ne.symm hp, Ne.symm hq, Ne.symm hs0]
    have h := delta_test P (by omega) hc _ hx0
    rw [quad_tri (fun a a' => (delta P a a' : ℝ)), norm_tri hpq hps hqs] at h
    simp only [delta_comm P q p, delta_comm P s p, delta_comm P s q] at h
    linarith
  -- ⟨1⟩1. Each entry of `e` off the diagonal is -1, 0 or 1.
  have hsmall : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → e p q = -1 ∨ e p q = 0 ∨ e p q = 1 := by
    intro p q hp hq hpq
    have h1 := htest p q 0 1 1 0 hp hq hpq hp hq (fun _ => rfl)
    have h2 := htest p q 0 1 (-1) 0 hp hq hpq hp hq (fun _ => rfl)
    rw [hD p p hp hp, hD q q hq hq, hD p q hp hq, hdiag p hp, hdiag q hq] at h1 h2
    norm_num at h1 h2
    have u1 : (e p q : ℝ) < 2 := by nlinarith
    have u2 : -(e p q : ℝ) < 2 := by nlinarith
    have v1 : e p q < 2 := by exact_mod_cast u1
    have v2 : -e p q < 2 := by exact_mod_cast u2
    omega
  -- ⟨1⟩2. Two nonzero entries `e p q`, `e q s` force `e p s = - e p q * e q s`.
  have hrule : ∀ p q s, p ≠ 0 → q ≠ 0 → s ≠ 0 → p ≠ q → p ≠ s → q ≠ s →
      e p q ≠ 0 → e q s ≠ 0 → e p s = -(e p q * e q s) := by
    intro p q s hp hq hs hpq hps hqs h1 h2
    have h := htest p q s (e p q) (Real.sqrt 2) (e q s) hp hq hpq hps hqs (fun h => absurd h hs)
    rw [hD p p hp hp, hD q q hq hq, hD s s hs hs, hD p q hp hq, hD p s hp hs, hD q s hq hs,
      hdiag p hp, hdiag q hq, hdiag s hs] at h
    have sq1 : ∀ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) → z ≠ 0 → (z : ℝ) ^ 2 = 1 := by
      intro z hz hz0
      rcases hz with rfl | rfl | rfl <;> simp_all
    have k1 := sq1 _ (hsmall p q hp hq hpq) h1
    have k2 := sq1 _ (hsmall q s hq hs hqs) h2
    -- The test gives `16 √2 + 8 * e p q * e q s * e p s ≤ 4 L < 16 √2`.
    have h3 : 8 * Real.sqrt 2 * (e p q : ℝ) ^ 2 + 8 * Real.sqrt 2 * (e q s : ℝ) ^ 2
        + 8 * ((e p q : ℝ) * e q s * e p s) ≤
        L * ((e p q : ℝ) ^ 2 + Real.sqrt 2 ^ 2 + (e q s : ℝ) ^ 2) := by
      simp only [Int.cast_zero, mul_zero, add_zero, zero_add] at h
      linarith
    rw [k1, k2, hs2] at h3
    have hneg : ((e p q * e q s * e p s : ℤ) : ℝ) < 0 := by
      push_cast; linarith
    exact sign_rule _ _ _ (hsmall p q hp hq hpq) (hsmall q s hq hs hqs) (hsmall p s hp hs hps)
      h1 h2 (by exact_mod_cast hneg)
  -- ⟨1⟩3. The rows of `e` have sum 0.
  have hrow : ∀ a, a ≠ 0 → ∑ c ∈ univ.erase 0, e a c = 0 := by
    intro a ha
    have h := sum_delta P ha
    have : ∑ c ∈ univ.erase (0 : V), delta P a c = 4 * ∑ c ∈ univ.erase 0, e a c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := hD a c ha (Finset.ne_of_mem_erase hc)
      exact_mod_cast this
    omega
  -- ⟨1⟩4. Q.E.D. Take `e v b = 1` and compare the rows `v` and `b`.
  obtain ⟨v, b, hv, hb, hpos'⟩ := exists_delta_pos P hns
  have hvb : v ≠ b := by rintro rfl; rw [delta_diag_of_apn P hapn hv] at hpos'; exact lt_irrefl _ hpos'
  have ht : e v b = 1 := by
    have h := hD v b hv hb
    have : (0 : ℝ) < 4 * e v b := by rw [← h]; exact_mod_cast hpos'
    have : 0 < e v b := by exact_mod_cast (by linarith : (0 : ℝ) < e v b)
    rcases hsmall v b hv hb hvb with h' | h' | h' <;> omega
  set S1 := ((univ.erase (0 : V)).erase v).erase b
  have hsplit : ∀ f : V → ℤ, ∑ c ∈ univ.erase 0, f c = f v + f b + ∑ c ∈ S1, f c := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hvb,
        Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩)]
    ring
  have hmem : ∀ c ∈ S1, c ≠ 0 ∧ c ≠ v ∧ c ≠ b := by
    intro c hc
    simp only [S1, Finset.mem_erase] at hc
    exact ⟨hc.2.2.1, hc.2.1, hc.1⟩
  -- For `c ∉ {0, v, b}`, `e b c = - e v c`.
  have hbc : ∀ c ∈ S1, e b c = -e v c := by
    intro c hc
    obtain ⟨hc0, hcv, hcb⟩ := hmem c hc
    by_cases hvc : e v c = 0
    · by_contra hne
      rw [hvc, neg_zero] at hne
      have := hrule v b c hv hb hc0 hvb (Ne.symm hcv) (Ne.symm hcb) (by rw [ht]; norm_num) hne
      rw [hvc, ht, one_mul, eq_comm, neg_eq_zero] at this
      exact hne this
    · have := hrule b v c hb hv hc0 (Ne.symm hvb) (Ne.symm hcb) (Ne.symm hcv)
        (by rw [hcomm, ht]; norm_num) hvc
      rw [this, hcomm b v, ht, one_mul]
  have hv' := hrow v hv
  have hb' := hrow b hb
  rw [hsplit] at hv' hb'
  rw [Finset.sum_congr rfl hbc, Finset.sum_neg_distrib, hcomm b v, ht, hdiag b hb] at hb'
  rw [hdiag v hv, ht] at hv'
  omega

/-- Under condition (★), one step changes the collision probability of a distribution on the
nonzero differences to exactly `(1 + coll μ) / N`. -/
lemma coll_step_eq_of_star (P : Equiv.Perm V) (hP : Star P) (μ : V → ℝ) (h0 : μ 0 = 0)
    (h1 : ∑ a, μ a = 1) :
    coll (fun c => ∑ a, μ a * kernel P a c) = (1 + coll μ) / N := by
  unfold coll
  rw [sum_sq_step]
  have hterm : ∀ a a', μ a * μ a' * gram P a a' =
      μ a * μ a' * (1 / N + 1 / N * (if a = a' then 1 else 0)) := by
    intro a a'
    by_cases ha : a = 0
    · simp [ha, h0]
    by_cases ha' : a' = 0
    · simp [ha', h0]
    rw [gram_eq_of_star P hP ha ha']
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Finset.mul_sum, h1]
  have : ∑ a, μ a * μ a = ∑ a, μ a ^ 2 := Finset.sum_congr rfl fun a _ => (sq _).symm
  rw [this]; simp only [mul_one, h1]; ring

/-- Under condition (★), the excess of the difference chain after `r` steps is exactly
`(N - 2) / N ^ r` from each nonzero start. -/
theorem excess_eq_of_star (P : Equiv.Perm V) (hP : Star P) (r : ℕ) {a : V} (ha : a ≠ 0) :
    (N - 1) * coll (diffLaw P r a) - 1 = (N - 2) / N ^ r := by
  have hpos := card_pos (G := V)
  induction r with
  | zero =>
    have : coll (diffLaw P 0 a) = 1 := by
      simp [coll, diffLaw, apply_ite (· ^ 2 : ℝ → ℝ)]
    rw [this, pow_zero, div_one]; ring
  | succ r ih =>
    have hstep := coll_step_eq_of_star P hP (diffLaw P r a) (diffLaw_zero_of_ne P r ha)
      (sum_diffLaw P r a)
    have heq : (fun c => ∑ b, diffLaw P r a b * kernel P b c) = diffLaw P (r + 1) a := rfl
    rw [heq] at hstep
    rw [hstep, pow_succ]
    have : coll (diffLaw P r a) = ((N - 2) / N ^ r + 1) / (N - 1) := by
      have hm : N - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by
          have := Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
          exact_mod_cast this
        linarith
      rw [eq_div_iff hm]; linarith [ih]
    rw [this]
    have hm : N - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by
        have := Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
        exact_mod_cast this
      linarith
    field_simp
    ring

end KeyAlternating
