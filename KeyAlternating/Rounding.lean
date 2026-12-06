import KeyAlternating.Mixing

/-!
# A lower bound on the error of each cipher

This file shows that the error after `r + 1` rounds is at least `1 / (2 * N ^ r)`, for each public
permutation and `N ≥ 3`. So no public permutation makes the error decrease faster than by the
factor `1 / N` per round. Under condition (★), `Mixing.lean` gives the factor `1 / √N`.

## Main results

* `tv_pair_ge`: the error after `r + 1` rounds is at least `1 / (2 * N ^ r)`.

## Notes

Each probability over `r` round keys is `k / N ^ r` for a natural number `k`. Because `N - 1` and
`N` have no common factor, `k * (N - 1) ≠ N ^ r`. So each of the `N - 1` nonzero differences has
a probability that differs from `1 / (N - 1)` by at least `1 / ((N - 1) * N ^ r)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

/-- For `N ≥ 3`, no natural number `k` satisfies `k * (N - 1) = N ^ r`. -/
lemma mul_pred_ne_pow {n : ℕ} (hn : 3 ≤ n) (k r : ℕ) : k * (n - 1) ≠ n ^ r := by
  intro h
  have hdvd : (n - 1) ∣ n ^ r := ⟨k, by rw [← h, mul_comm]⟩
  have hcop : Nat.Coprime (n - 1) (n ^ r) := by
    apply Nat.Coprime.pow_right
    have := (Nat.coprime_self_add_right (m := n - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have := Nat.Coprime.eq_one_of_dvd hcop hdvd
  omega

/-- **Rounding bound.** For `N ≥ 3` and each public permutation `P`, the error after `r + 1`
rounds is at least `1 / (2 * N ^ r)`. -/
theorem tv_pair_ge (P : Equiv.Perm G) (r : ℕ) (x x' : G) (hN : 3 ≤ Fintype.card G) :
    1 / (2 * N ^ r) ≤
      tv (law fun K : Fin (r + 1) → G => (cipher P (r + 1) K x, cipher P (r + 1) K x'))
        (unifPair G) := by
  have hpos := card_pos (G := G)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (0 : ℝ) < N - 1 := by linarith
  rw [tv_pair_eq, ← law_diff]
  set f : (Fin r → G) → G := fun K => cipher P r K x' - cipher P r K x
  -- Each nonzero cell differs from `1 / (N - 1)` by at least `1 / ((N - 1) * N ^ r)`.
  have hcell : ∀ b : G, b ≠ 0 →
      1 / ((N - 1) * N ^ r) ≤ |law f b - unifNZ G b| := by
    intro b hb
    set k := #{K : Fin r → G | f K = b}
    have hlaw : law f b = (k : ℝ) / N ^ r := by
      simp [law, Finset.sum_boole, k]
    have hint : (1 : ℝ) ≤ |(k : ℝ) * (N - 1) - N ^ r| := by
      have hne : ((k * (Fintype.card G - 1) : ℕ) : ℤ) - ((Fintype.card G ^ r : ℕ) : ℤ) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast mul_pred_ne_pow hN k r
      have h1 := Int.one_le_abs hne
      have hcast : ((((k * (Fintype.card G - 1) : ℕ) : ℤ) - ((Fintype.card G ^ r : ℕ) : ℤ) : ℤ) :
          ℝ) = (k : ℝ) * (N - 1) - N ^ r := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card G)]
        ring
      rw [← hcast]
      exact_mod_cast h1
    rw [hlaw]
    simp only [unifNZ, hb, ite_false]
    have : (k : ℝ) / N ^ r - 1 / (N - 1) = ((k : ℝ) * (N - 1) - N ^ r) / ((N - 1) * N ^ r) := by
      field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hm (by positivity))]
    gcongr
  -- Sum over the `N - 1` nonzero cells.
  have hsum : 1 / N ^ r ≤ ∑ b, |law f b - unifNZ G b| := by
    calc 1 / N ^ r = ∑ b ∈ univ.erase (0 : G), 1 / ((N - 1) * N ^ r) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          field_simp
      _ ≤ ∑ b ∈ univ.erase (0 : G), |law f b - unifNZ G b| :=
          Finset.sum_le_sum fun b hb => hcell b (Finset.ne_of_mem_erase hb)
      _ ≤ ∑ b, |law f b - unifNZ G b| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
  unfold tv
  calc 1 / (2 * N ^ r) = 1 / 2 * (1 / N ^ r) := by ring
    _ ≤ 1 / 2 * ∑ b, |law f b - unifNZ G b| := by gcongr

end KeyAlternating
