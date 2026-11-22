import KeyAlternating.DiffChain

/-!
# Exact pairwise independence is impossible

This file shows that no cipher is pairwise independent with error 0 when `N ≥ 3`.
For `𝔽₂ⁿ`, this is the case `n ≥ 2`.

## Main results

* `not_exact_pairwise`: for each public permutation and each number of rounds, the law of two
  outputs is not the uniform pair distribution.

## Notes

Each probability over the round keys is a multiple of `1 / N ^ r`.
The uniform pair distribution gives `1 / (N * (N - 1))` to each pair.
Because `N - 1` and `N` have no common factor, `N * (N - 1)` divides `N ^ r` only if `N ≤ 2`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- For `N ≥ 3`, the law of the outputs of two distinct inputs is not the uniform pair
distribution. This holds for each public permutation `P` and each number of rounds `r`. -/
theorem not_exact_pairwise (P : Equiv.Perm G) (r : ℕ) {x x' : G} (hx : x ≠ x')
    (hN : 3 ≤ Fintype.card G) :
    law (fun K : Fin r → G => (cipher P r K x, cipher P r K x')) ≠ unifPair G := by
  intro h
  have hv := congrFun h (x, x')
  set n := Fintype.card G with hn
  set k := #{K : Fin r → G | (cipher P r K x, cipher P r K x') = (x, x')}
  have hlaw : law (fun K : Fin r → G => (cipher P r K x, cipher P r K x')) (x, x') =
      (k : ℝ) / (n : ℝ) ^ r := by
    simp [law, Finset.sum_boole, k, n]
  rw [hlaw] at hv
  simp only [unifPair, hx, ite_false, ← hn] at hv
  have hn1 : (1 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hpos : (0 : ℝ) < n := by linarith
  have hreal : (k : ℝ) * (n * (n - 1)) = n ^ r := by
    rw [div_eq_div_iff (by positivity) (by nlinarith)] at hv
    linarith
  have key : k * (n * (n - 1)) = n ^ r := by
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    exact_mod_cast (by rw [this]; exact hreal : (k : ℝ) * (n * ((n - 1 : ℕ) : ℝ)) = n ^ r)
  have hdvd : (n - 1) ∣ n ^ r := ⟨k * n, by rw [← key]; ring⟩
  have hcop : Nat.Coprime (n - 1) (n ^ r) := by
    apply Nat.Coprime.pow_right
    have := (Nat.coprime_self_add_right (m := n - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have := Nat.Coprime.eq_one_of_dvd hcop hdvd
  omega

end KeyAlternating
