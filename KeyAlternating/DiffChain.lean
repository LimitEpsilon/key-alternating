import KeyAlternating.Basic

/-!
# The difference chain

This file shows that the differences of the cipher form a Markov chain, the difference chain.
The bounds in `Mixing.lean` use this chain.

## Main results

* `law_diff`: the output difference after `r` rounds has the distribution of the difference
  chain after `r` steps.
* `unifNZ_stationary`: the uniform difference distribution is stationary for the difference chain.
* `diffLaw_zero_of_ne`: the difference chain from a nonzero difference never reaches 0.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

section Law

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

/-- A law is nonnegative. -/
lemma law_nonneg (f : Ω → α) (a : α) : 0 ≤ law f a := by
  unfold law; positivity

/-- The mean of `g ∘ f` for a uniform argument is the sum of `g` against the law of `f`. -/
lemma sum_law_mul [Fintype α] (f : Ω → α) (g : α → ℝ) :
    ∑ a, law f a * g a = (∑ ω, g (f ω)) / Fintype.card Ω := by
  simp only [law, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

/-- A law has sum 1. -/
lemma sum_law [Fintype α] [Nonempty Ω] (f : Ω → α) : ∑ a, law f a = 1 := by
  have := sum_law_mul f (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  rw [this, div_self]
  exact_mod_cast Fintype.card_ne_zero

/-- A law is 0 at a value that the function never takes. -/
lemma law_eq_zero_of_ne (f : Ω → α) (a : α) (h : ∀ ω, f ω ≠ a) : law f a = 0 := by
  simp [law, h]

end Law

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A sum over `r + 1` round keys is a sum over the first `r` round keys and the last one. -/
lemma sum_keys_succ {β : Type*} [AddCommMonoid β] (r : ℕ) (f : (Fin (r + 1) → G) → β) :
    ∑ K, f K = ∑ K : Fin r → G, ∑ k : G, f (Fin.snoc K k) := by
  rw [← (Fin.snocEquiv (fun _ => G)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The cipher with 0 rounds is the identity. -/
@[simp] lemma cipher_zero (P : Equiv.Perm G) (K : Fin 0 → G) (x : G) : cipher P 0 K x = x := rfl

/-- The last round adds the last round key and then applies `P`. -/
@[simp] lemma cipher_snoc (P : Equiv.Perm G) (r : ℕ) (K : Fin r → G) (k x : G) :
    cipher P (r + 1) (Fin.snoc K k) x = P (k + cipher P r K x) := by
  simp [cipher]

/-- The cipher with fixed round keys is injective. -/
lemma cipher_injective (P : Equiv.Perm G) (r : ℕ) (K : Fin r → G) :
    Function.Injective (cipher P r K) := by
  induction r with
  | zero => exact fun x y h => h
  | succ r ih =>
    intro x y h
    simp only [cipher] at h
    exact ih _ (add_left_cancel (P.injective h))

/-- There are `N ^ r` lists of `r` round keys. -/
lemma card_keys (r : ℕ) : (Fintype.card (Fin r → G) : ℝ) = (Fintype.card G : ℝ) ^ r := by
  simp

/-- The group is not empty. -/
lemma card_pos : (0 : ℝ) < Fintype.card G := by
  exact_mod_cast Fintype.card_pos

/-- A sum over the group does not change when the summation variable moves by `c`. -/
lemma sum_add_right {β : Type*} [AddCommMonoid β] (g : G → β) (c : G) :
    ∑ k, g (k + c) = ∑ u, g u :=
  Equiv.sum_comp (Equiv.addRight c) g

/-- The kernel is the difference table divided by `N`. -/
lemma kernel_eq (P : Equiv.Perm G) (a b : G) :
    kernel P a b = (ddt P a b : ℝ) / Fintype.card G := by
  simp [kernel, law, ddt, Finset.sum_boole]

/-- The kernel is nonnegative. -/
lemma kernel_nonneg (P : Equiv.Perm G) (a b : G) : 0 ≤ kernel P a b := law_nonneg _ _

/-- The output difference after `r` rounds has the distribution of the difference chain after
`r` steps from the input difference. The proof adds one round at a time. The last round key
is uniform and independent of the earlier round keys. -/
theorem law_diff (P : Equiv.Perm G) (r : ℕ) (x x' : G) :
    law (fun K : Fin r → G => cipher P r K x' - cipher P r K x) = diffLaw P r (x' - x) := by
  induction r with
  | zero =>
    funext b
    by_cases h : x' - x = b <;> simp [law, diffLaw, h]
  | succ r ih =>
    funext b
    have hN := (card_pos (G := G)).ne'
    -- The last round key gives one step of the kernel.
    have step : ∀ K : Fin r → G,
        (∑ k : G, if P (k + cipher P r K x') - P (k + cipher P r K x) = b
            then (1 : ℝ) else 0) =
          Fintype.card G * kernel P (cipher P r K x' - cipher P r K x) b := by
      intro K
      set c := cipher P r K x
      set c' := cipher P r K x'
      have : ∀ k, k + c' = (k + c) + (c' - c) := fun k => by abel
      simp_rw [this]
      rw [sum_add_right (fun u => if P (u + (c' - c)) - P u = b then (1 : ℝ) else 0) c]
      simp only [kernel, law]
      field_simp
    calc law (fun K : Fin (r + 1) → G => cipher P (r + 1) K x' - cipher P (r + 1) K x) b
        = (∑ K : Fin r → G, kernel P (cipher P r K x' - cipher P r K x) b)
            / Fintype.card (Fin r → G) := by
          simp only [law]
          rw [sum_keys_succ]
          simp only [cipher_snoc, step, ← Finset.mul_sum, card_keys, pow_succ]
          field_simp
      _ = ∑ c, law (fun K : Fin r → G => cipher P r K x' - cipher P r K x) c * kernel P c b :=
          (sum_law_mul _ (fun c => kernel P c b)).symm
      _ = diffLaw P (r + 1) (x' - x) b := by rw [ih]; rfl

/-- The difference chain from `a` is the law of the output difference for the inputs `0`
and `a`. -/
lemma diffLaw_eq_law (P : Equiv.Perm G) (r : ℕ) (a : G) :
    diffLaw P r a = law (fun K : Fin r → G => cipher P r K a - cipher P r K 0) := by
  rw [law_diff]; simp

/-- The difference chain gives nonnegative values. -/
lemma diffLaw_nonneg (P : Equiv.Perm G) (r : ℕ) (a b : G) : 0 ≤ diffLaw P r a b := by
  rw [diffLaw_eq_law]; exact law_nonneg _ _

/-- The difference chain gives a distribution. -/
lemma sum_diffLaw (P : Equiv.Perm G) (r : ℕ) (a : G) : ∑ b, diffLaw P r a b = 1 := by
  rw [diffLaw_eq_law]; exact sum_law _

/-- The difference chain from a nonzero difference never reaches the difference 0. -/
lemma diffLaw_zero_of_ne (P : Equiv.Perm G) (r : ℕ) {a : G} (ha : a ≠ 0) :
    diffLaw P r a 0 = 0 := by
  rw [diffLaw_eq_law]
  refine law_eq_zero_of_ne _ _ fun K h => ha ?_
  exact cipher_injective P r K (sub_eq_zero.mp h)

/-- Each column of the difference table has sum `N`. For each `u`, exactly one `a` gives
`P (u + a) - P u = b`. -/
lemma sum_ddt_left (P : Equiv.Perm G) (b : G) : ∑ a, (ddt P a b : ℝ) = Fintype.card G := by
  have : ∀ u : G, (∑ a : G, if P (u + a) - P u = b then (1 : ℝ) else 0) = 1 := by
    intro u
    have hiff : ∀ a, (P (u + a) - P u = b) ↔ a = P.symm (b + P u) - u := by
      intro a
      constructor
      · intro h
        rw [← h, sub_add_cancel, Equiv.symm_apply_apply]; abel
      · intro h; subst h; simp
    simp_rw [hiff]; simp
  simp only [ddt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  simp [this]

/-- The uniform difference distribution is stationary for the difference chain.
This holds for each public permutation `P`. -/
theorem unifNZ_stationary (P : Equiv.Perm G) (b : G) :
    ∑ a, unifNZ G a * kernel P a b = unifNZ G b := by
  have hN := (card_pos (G := G)).ne'
  have hk0 : ∀ a, a ≠ 0 → kernel P a 0 = 0 := by
    intro a ha
    refine law_eq_zero_of_ne _ _ fun u h => ha ?_
    exact add_eq_left.mp (P.injective (sub_eq_zero.mp h))
  have hb : ∀ b, b ≠ 0 → kernel P 0 b = 0 := by
    intro b hb
    exact law_eq_zero_of_ne _ _ fun u h => hb (by simpa using h.symm)
  by_cases hb0 : b = 0
  · subst hb0
    refine (Finset.sum_eq_zero fun a _ => ?_).trans (by simp [unifNZ])
    by_cases ha : a = 0
    · simp [ha, unifNZ]
    · simp [hk0 a ha]
  · have : ∀ a, unifNZ G a * kernel P a b = (1 / ((Fintype.card G : ℝ) - 1)) * kernel P a b := by
      intro a
      by_cases ha : a = 0
      · simp [ha, hb b hb0, unifNZ]
      · simp [unifNZ, ha]
    simp_rw [this, ← Finset.mul_sum, kernel_eq, ← Finset.sum_div, sum_ddt_left, div_self hN]
    simp [unifNZ, hb0]

end KeyAlternating
