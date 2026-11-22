import KeyAlternating.DiffChain

/-!
# Mixing of the difference chain and pairwise independence

This file proves the bound on the error of pairwise independence under condition (★).
`RandomPerm.lean` restates the bound against a uniform random permutation.

## Main results

* `tv_pair_eq`: the error after `r + 1` rounds equals the statistical distance of the
  difference chain after `r` steps from the uniform difference distribution.
* `tv_sq_le_coll`: the square of twice the statistical distance is at most the excess.
* `coll_step`: a bound on the Gram matrix of a kernel gives a bound on the collision probability
  after one step.
* `excess_coll_le`: under condition (★), each step divides the excess by `N` or more.
* `tv_pair_le`: under condition (★), the error after `r + 1` rounds is at most
  `1 / 2 * √((N - 2) / N ^ r)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

/-! ### From pairs to differences -/

/-- The law of the two outputs after `r + 1` rounds at `(y, y')`. It is the difference chain
after `r` steps at `P.symm y' - P.symm y`, divided by `N`. -/
lemma law_pair_succ (P : Equiv.Perm G) (r : ℕ) (x x' y y' : G) :
    law (fun K : Fin (r + 1) → G => (cipher P (r + 1) K x, cipher P (r + 1) K x')) (y, y') =
      diffLaw P r (x' - x) (P.symm y' - P.symm y) / N := by
  have hN := (card_pos (G := G)).ne'
  have step : ∀ K : Fin r → G,
      (∑ k : G, if (P (k + cipher P r K x), P (k + cipher P r K x')) = (y, y')
          then (1 : ℝ) else 0) =
        if cipher P r K x' - cipher P r K x = P.symm y' - P.symm y then 1 else 0 := by
    intro K
    set c := cipher P r K x
    set c' := cipher P r K x'
    have : ∀ k, k + c' = (k + c) + (c' - c) := fun k => by abel
    simp_rw [this]
    rw [sum_add_right (fun u => if (P u, P (u + (c' - c))) = (y, y') then (1 : ℝ) else 0) c]
    have hiff : ∀ u, ((P u, P (u + (c' - c))) = (y, y')) ↔
        (u = P.symm y ∧ c' - c = P.symm y' - P.symm y) := by
      intro u
      simp only [Prod.mk.injEq, ← Equiv.eq_symm_apply]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [← h]; abel⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [h]; abel⟩
    simp_rw [hiff]
    by_cases h : c' - c = P.symm y' - P.symm y <;> simp [h]
  rw [← law_diff]
  simp only [law]
  rw [sum_keys_succ]
  simp only [cipher_snoc, step, card_keys, pow_succ]
  field_simp

/-- After `r + 1` rounds, the error of pairwise independence equals the statistical distance of
the difference chain after `r` steps from the uniform difference distribution.
This holds for each public permutation `P`. The last round key makes the first output uniform
and independent of the difference. -/
theorem tv_pair_eq (P : Equiv.Perm G) (r : ℕ) (x x' : G) :
    tv (law fun K : Fin (r + 1) → G => (cipher P (r + 1) K x, cipher P (r + 1) K x'))
        (unifPair G) =
      tv (diffLaw P r (x' - x)) (unifNZ G) := by
  have hN := (card_pos (G := G)).ne'
  set μ := diffLaw P r (x' - x)
  have hterm : ∀ y y' : G,
      |law (fun K : Fin (r + 1) → G => (cipher P (r + 1) K x, cipher P (r + 1) K x')) (y, y')
          - unifPair G (y, y')| =
        |μ (P.symm y' - P.symm y) - unifNZ G (P.symm y' - P.symm y)| / N := by
    intro y y'
    have hU : unifPair G (y, y') = unifNZ G (P.symm y' - P.symm y) / N := by
      by_cases h : y = y'
      · simp [unifPair, unifNZ, h]
      · have h' : P.symm y' - P.symm y ≠ 0 :=
          sub_ne_zero.mpr fun e => h (P.symm.injective e).symm
        simp only [unifPair, unifNZ, h, h', ite_false, div_div]
        rw [mul_comm]
    rw [law_pair_succ, hU, ← sub_div, abs_div, abs_of_pos card_pos]
  unfold tv
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  have : ∀ y : G, ∑ y' : G, |μ (P.symm y' - P.symm y) - unifNZ G (P.symm y' - P.symm y)| / N
      = (∑ d : G, |μ d - unifNZ G d|) / N := by
    intro y
    rw [← Finset.sum_div]
    congr 1
    exact Equiv.sum_comp (P.symm.trans (Equiv.subRight (P.symm y)))
      (fun d => |μ d - unifNZ G d|)
  simp_rw [this]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ### From the collision probability to the statistical distance -/

/-- For a distribution `μ` on nonzero differences, the square of twice its statistical distance
from the uniform difference distribution is at most its excess. The proof uses the
Cauchy–Schwarz inequality on the `N - 1` nonzero differences. -/
theorem tv_sq_le_coll (μ : G → ℝ) (h0 : μ 0 = 0) (h1 : ∑ b, μ b = 1)
    (hN : (1 : ℝ) < N) :
    (2 * tv μ (unifNZ G)) ^ 2 ≤ (N - 1) * coll μ - 1 := by
  have hN1 : N - 1 ≠ 0 := by linarith
  set ind : G → ℝ := fun b => if b = 0 then 0 else 1
  have hind : ∀ b, ind b * |μ b - unifNZ G b| = |μ b - unifNZ G b| := by
    intro b; by_cases hb : b = 0 <;> simp [ind, hb, h0, unifNZ]
  have hcard : ∑ b : G, ind b ^ 2 = N - 1 := by
    have : ∀ b, ind b ^ 2 = ind b := fun b => by by_cases hb : b = 0 <;> simp [ind, hb]
    simp_rw [this]
    simp only [ind, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Nat.cast_sub Fintype.card_pos]
  -- Apply the Cauchy–Schwarz inequality with the indicator of the nonzero differences.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ind (fun b => |μ b - unifNZ G b|)
  simp_rw [hind, hcard, sq_abs] at hcs
  -- The squared distance to the uniform difference distribution is `coll μ - 1 / (N - 1)`.
  have hl2 : ∑ b, (μ b - unifNZ G b) ^ 2 = coll μ - 1 / (N - 1) := by
    have : ∀ b, (μ b - unifNZ G b) ^ 2 =
        μ b ^ 2 - 2 / (N - 1) * μ b + ind b / (N - 1) ^ 2 := by
      intro b; by_cases hb : b = 0
      · simp [hb, h0, unifNZ, ind]
      · simp only [unifNZ, hb, ite_false, ind]; field_simp; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, h1, coll]
    have : ∑ b : G, ind b = N - 1 := by
      rw [← hcard]; congr 1; funext b; by_cases hb : b = 0 <;> simp [ind, hb]
    rw [this]; field_simp; ring
  unfold tv
  calc (2 * (1 / 2 * ∑ b, |μ b - unifNZ G b|)) ^ 2 = (∑ b, |μ b - unifNZ G b|) ^ 2 := by ring
    _ ≤ (N - 1) * ∑ b, (μ b - unifNZ G b) ^ 2 := hcs
    _ = (N - 1) * coll μ - 1 := by rw [hl2]; field_simp

/-! ### The collision probability after one step -/

/-- A bound on the Gram matrix of a kernel `M` gives a bound on the collision probability after
one step. The Gram bound is `A + B` on the diagonal and `A` off the diagonal, for nonzero
differences. Then each distribution `μ` on nonzero differences satisfies
`coll (μ M) ≤ A + B * coll μ`. -/
theorem coll_step (M : G → G → ℝ) (A B : ℝ)
    (hM : ∀ a a' : G, a ≠ 0 → a' ≠ 0 →
      ∑ c, M a c * M a' c ≤ A + B * (if a = a' then 1 else 0))
    (μ : G → ℝ) (hμ : ∀ a, 0 ≤ μ a) (h0 : μ 0 = 0) (h1 : ∑ a, μ a = 1) :
    coll (fun c => ∑ a, μ a * M a c) ≤ A + B * coll μ := by
  unfold coll
  calc ∑ c, (∑ a, μ a * M a c) ^ 2
      = ∑ a, ∑ a', μ a * μ a' * ∑ c, M a c * M a' c := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => by ring
    _ ≤ ∑ a, ∑ a', μ a * μ a' * (A + B * (if a = a' then 1 else 0)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => ?_
        by_cases ha : a = 0
        · simp [ha, h0]
        by_cases ha' : a' = 0
        · simp [ha', h0]
        exact mul_le_mul_of_nonneg_left (hM a a' ha ha') (mul_nonneg (hμ a) (hμ a'))
    _ = A * (∑ a, μ a) ^ 2 + B * ∑ a, μ a ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a' _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
          simp; ring
    _ = A + B * ∑ a, μ a ^ 2 := by rw [h1]; ring

/-- Condition (★) gives the Gram bound with `A = B = 1 / N` for the kernel. -/
lemma kernel_gram (P : Equiv.Perm G) (hP : Star P) (a a' : G) (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ c, kernel P a c * kernel P a' c ≤ 1 / N + 1 / N * (if a = a' then 1 else 0) := by
  have hpos := card_pos (G := G)
  have h := hP a a' ha ha'
  have h' : (∑ c, (ddt P a c : ℝ) * ddt P a' c) ≤ N * (if a = a' then 2 else 1) := by
    exact_mod_cast h
  simp_rw [kernel_eq, div_mul_div_comm, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine h'.trans (le_of_eq ?_)
  split_ifs <;> field_simp <;> ring

/-! ### The bound on the error -/

/-- Under condition (★), the excess of the difference chain after `r` steps is at most
`(N - 2) / N ^ r`. Each step divides the excess by `N` or more, and the excess at the start
is `N - 2`. -/
theorem excess_coll_le (P : Equiv.Perm G) (hP : Star P) (r : ℕ) {a : G} (ha : a ≠ 0) :
    (N - 1) * coll (diffLaw P r a) - 1 ≤ (N - 2) / N ^ r := by
  have hpos := card_pos (G := G)
  induction r with
  | zero =>
    have : coll (diffLaw P 0 a) = 1 := by
      simp [coll, diffLaw, apply_ite (· ^ 2 : ℝ → ℝ)]
    rw [this, pow_zero, div_one]; linarith
  | succ r ih =>
    have hstep := coll_step (kernel P) (1 / N) (1 / N) (kernel_gram P hP)
      (diffLaw P r a) (diffLaw_nonneg P r a) (diffLaw_zero_of_ne P r ha) (sum_diffLaw P r a)
    have heq : (fun c => ∑ b, diffLaw P r a b * kernel P b c) = diffLaw P (r + 1) a := rfl
    rw [heq] at hstep
    have hN1 : 0 ≤ N - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
      linarith
    calc (N - 1) * coll (diffLaw P (r + 1) a) - 1
        ≤ (N - 1) * (1 / N + 1 / N * coll (diffLaw P r a)) - 1 := by
          gcongr
      _ = ((N - 1) * coll (diffLaw P r a) - 1) / N := by field_simp; ring
      _ ≤ (N - 2) / N ^ r / N := by gcongr
      _ = (N - 2) / N ^ (r + 1) := by rw [pow_succ, div_div]

/-- Under condition (★), the cipher with `r + 1` rounds is pairwise independent with error
`1 / 2 * √((N - 2) / N ^ r)`. For `𝔽₂ⁿ`, the error is less than `2 ^ (-(n * (r - 1) / 2) - 1)`.
For example, 3 rounds give an error less than `2 ^ (-n / 2 - 1)`. -/
theorem tv_pair_le (P : Equiv.Perm G) (hP : Star P) (r : ℕ) {x x' : G} (hx : x ≠ x') :
    tv (law fun K : Fin (r + 1) → G => (cipher P (r + 1) K x, cipher P (r + 1) K x'))
        (unifPair G) ≤ 1 / 2 * Real.sqrt ((N - 2) / N ^ r) := by
  have ha : x' - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hN : (1 : ℝ) < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨x, x', hx⟩
  rw [tv_pair_eq]
  have h1 := tv_sq_le_coll (diffLaw P r (x' - x)) (diffLaw_zero_of_ne P r ha)
    (sum_diffLaw P r _) hN
  have h2 := (h1.trans (excess_coll_le P hP r ha))
  have h3 := Real.abs_le_sqrt h2
  have h4 : 0 ≤ tv (diffLaw P r (x' - x)) (unifNZ G) := by
    unfold tv; positivity
  rw [abs_of_nonneg (by positivity)] at h3
  linarith

/-- Under condition (★), the cipher with `r + 2` rounds has an error `ε` with
`(2 * ε) ^ 2 ≤ 1 / N ^ r`. This form gives the number of rounds for a target error. -/
theorem tv_pair_sq_le (P : Equiv.Perm G) (hP : Star P) (r : ℕ) {x x' : G} (hx : x ≠ x') :
    (2 * tv (law fun K : Fin (r + 2) → G => (cipher P (r + 2) K x, cipher P (r + 2) K x'))
        (unifPair G)) ^ 2 ≤ 1 / N ^ r := by
  have ha : x' - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hN : (1 : ℝ) < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨x, x', hx⟩
  rw [tv_pair_eq]
  refine ((tv_sq_le_coll _ (diffLaw_zero_of_ne P _ ha) (sum_diffLaw P _ _) hN).trans
    (excess_coll_le P hP (r + 1) ha)).trans ?_
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by linarith : (0 : ℝ) < N) r]

end KeyAlternating
