import KeyAlternating.EvenDim

/-!
# Equality in the bound on spectral uniformity

This file gives two tests for condition (★). It also gives a lower bound on the
statistical distance from each nonzero input difference.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Condition (★) requires the APN property. -/
theorem Star.apn {P : Equiv.Perm V} (hP : Star P) : APN P := by
  intro a ha b
  by_contra! h
  obtain ⟨k, hk⟩ := even_ddt P ha b
  have lower := gram_diag_ge_of_four P ha (b₀ := b) (by omega)
  rw [gram_eq_of_star P hP ha ha, ite_eq_left rfl] at lower
  have := card_pos (G := V)
  field_simp at lower
  linarith

/-- The common output differences of 2 rows of the difference table. -/
def overlap (P : Equiv.Perm V) (a c : V) : Finset V :=
  {b | 0 < ddt P a b ∧ 0 < ddt P c b}

/-- For APN permutations the integer Gram entries count common output differences 4 times. -/
lemma apn_gram {P : Equiv.Perm V} (h : APN P) {a c : V} (ha : a ≠ 0) (hc : c ≠ 0) :
    ∑ b, ddt P a b * ddt P c b = 4 * (overlap P a c).card := by
  rw [overlap, card_filter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have eqn : ∀ x, x ≠ 0 → ddt P x b = 0 ∨ ddt P x b = 2 := by
    intro x hx
    have := h x hx b
    have := ddt_ne_one P hx b
    omega
  rcases eqn a ha with h₁ | h₁ <;> rcases eqn c hc with h₂ | h₂ <;> simp [h₁, h₂]

/-- The APN property and the sizes of the intersections characterize condition (★). -/
theorem star_iff_overlap (P : Equiv.Perm V) :
    Star P ↔ APN P ∧ ∀ a c, a ≠ 0 → c ≠ 0 → a ≠ c →
      4 * (overlap P a c).card = Fintype.card V := by
  constructor
  · intro h
    refine ⟨h.apn, fun a c ha hc hne => ?_⟩
    have e := gram_int_of_star P h ha hc
    rw [ite_eq_right hne, add_zero, mul_one] at e
    rw [← apn_gram h.apn ha hc]
    exact_mod_cast e
  · rintro ⟨h, he⟩ a c ha hc
    by_cases hac : a = c
    · subst c
      have e := delta_diag_of_apn P h ha
      simp only [delta, sub_eq_zero] at e
      rw [ite_eq_left rfl]
      exact le_of_eq (by exact_mod_cast e)
    · rw [ite_eq_right hac, mul_one, apn_gram h ha hc, he a c ha hc hac]

/-- The signed form of condition (★) subtracts 1 from each nonzero column. -/
theorem star_iff_signed (P : Equiv.Perm V) :
    Star P ↔ ∀ a c, a ≠ 0 → c ≠ 0 →
      ∑ b ∈ univ.erase 0, ((ddt P a b : ℤ) - 1) * (ddt P c b - 1 : ℤ) =
        (if a = c then (Fintype.card V : ℤ) else 0) - 1 := by
  have e (a c : V) (ha : a ≠ 0) (hc : c ≠ 0) :
      ∑ b ∈ univ.erase 0, ((ddt P a b : ℤ) - 1) * (ddt P c b - 1 : ℤ) =
      ∑ b, (ddt P a b : ℤ) * ddt P c b - Fintype.card V - 1 := by
    rw [sum_erase_eq_sub (mem_univ _), ddt_zero_right P ha, ddt_zero_right P hc]
    have row (x : V) : ∑ b, (ddt P x b : ℤ) = Fintype.card V := by
      exact_mod_cast sum_ddt_right P x
    simp only [sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib, row, sum_const,
      card_univ, nsmul_eq_mul]
    ring
  constructor
  · intro h a c ha hc
    rw [e a c ha hc, gram_int_of_star P h ha hc]
    split_ifs <;> ring
  · intro h a c ha hc
    have he := h a c ha hc
    rw [e a c ha hc] at he
    have eq : ∑ b, (ddt P a b : ℤ) * ddt P c b =
        Fintype.card V * (if a = c then 2 else 1 : ℤ) := by
      split_ifs at he ⊢ <;> linarith
    split_ifs at eq ⊢ <;> exact le_of_eq (by exact_mod_cast eq)

local notation "N" => (Fintype.card V : ℝ)

/-- The uniform difference distribution has sum 1 when a nonzero difference exists. -/
lemma sum_uniform (hN : 1 < N) : ∑ b, unifNZ V b = 1 := by
  simp only [unifNZ, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]
  have : 0 < N - 1 := by linarith
  field_simp

/-- For a vector of sum 0 the squared one-norm is at least twice the squared two-norm. -/
lemma centered_norm {v : V → ℝ} (hv : ∑ a, v a = 0) :
    2 * ∑ a, v a ^ 2 ≤ (∑ a, |v a|) ^ 2 := by
  have point (a : V) : 2 * |v a| ≤ ∑ b, |v b| := by
    have h := abs_sum_le_sum_abs v (univ.erase a)
    rw [sum_erase_eq_sub (mem_univ _), hv, zero_sub, abs_neg,
      sum_erase_eq_sub (mem_univ _)] at h
    linarith
  rw [mul_sum, sq, sum_mul]
  refine sum_le_sum fun a _ => ?_
  nlinarith [mul_le_mul_of_nonneg_left (point a) (abs_nonneg (v a)), sq_abs (v a)]

/-- Condition (★) gives a lower bound on the statistical distance at each step. -/
theorem star_tv_lower (P : Equiv.Perm V) (hP : Star P) (k : ℕ) {a : V} (ha : a ≠ 0) :
    (N - 2) / N ^ k ≤ 2 * (N - 1) * tv (diffLaw P k a) (unifNZ V) ^ 2 := by
  have hN : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
  have h := centered_norm (v := fun b => diffLaw P k a b - unifNZ V b)
    (by rw [sum_sub_distrib, sum_diffLaw, sum_uniform hN, sub_self])
  rw [sum_sq_sub_unifNZ _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P k a) hN] at h
  rw [← excess_eq_of_star P hP k ha, tv]
  have ht : 0 < N - 1 := by linarith
  have e := mul_le_mul_of_nonneg_left h ht.le
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, mul_sub, mul_one_div_cancel ht.ne'] at e
  linarith

end KeyAlternating
