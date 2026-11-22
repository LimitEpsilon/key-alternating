import KeyAlternating.Mixing

/-!
# A uniform random permutation

This file shows that a uniform random permutation gives the uniform pair distribution.
With it, the bound of `Mixing.lean` compares the cipher with a uniform random permutation.

## Main results

* `law_randomPerm_pair`: for `x ≠ x'`, the law of `(π x, π x')` for a uniform random
  permutation `π` is the uniform pair distribution.
* `almost_pairwise_independent`: under condition (★), the bound of `Mixing.lean` holds against
  the outputs of a uniform random permutation.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- For two pairs of distinct elements, a permutation takes the first pair to the second pair. -/
lemma exists_perm_pair {y y' z z' : G} (hy : y ≠ y') (hz : z ≠ z') :
    ∃ σ : Equiv.Perm G, σ y = z ∧ σ y' = z' := by
  set w := Equiv.swap y z y'
  have hwz : w ≠ z := by
    intro h
    have : Equiv.swap y z y' = Equiv.swap y z y := by rw [Equiv.swap_apply_left]; exact h
    exact hy ((Equiv.swap y z).injective this).symm
  refine ⟨(Equiv.swap y z).trans (Equiv.swap w z'), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hwz.symm hz
  · simp [Equiv.trans_apply, w]

/-- The law of `(π x, π x')` does not change when a permutation `σ` acts on the values.
The map `π ↦ σ * π` is a bijection of the permutations. -/
lemma law_perm_invariant (σ : Equiv.Perm G) (x x' y y' : G) :
    law (fun π : Equiv.Perm G => (π x, π x')) (σ y, σ y') =
      law (fun π : Equiv.Perm G => (π x, π x')) (y, y') := by
  unfold law
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Equiv.Perm.mul_apply]

/-- For `x ≠ x'`, the law of `(π x, π x')` for a uniform random permutation `π` is the uniform
pair distribution. The law is 0 on the diagonal and has the same value on each other pair. -/
theorem law_randomPerm_pair {x x' : G} (hx : x ≠ x') :
    law (fun π : Equiv.Perm G => (π x, π x')) = unifPair G := by
  set L := law (fun π : Equiv.Perm G => (π x, π x'))
  set c := L (x, x')
  have hdiag : ∀ y, L (y, y) = 0 := fun y =>
    law_eq_zero_of_ne _ _ fun π h => hx (π.injective ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm))
  have hoff : ∀ y y', y ≠ y' → L (y, y') = c := by
    intro y y' hy
    obtain ⟨σ, h1, h2⟩ := exists_perm_pair hx hy
    rw [← h1, ← h2]
    exact law_perm_invariant σ x x' x x'
  have hL : ∀ p : G × G, L p = if p.1 = p.2 then 0 else c := by
    rintro ⟨y, y'⟩
    by_cases h : y = y'
    · subst h; simp [hdiag]
    · simp [h, hoff y y' h]
  have hsum := sum_law (fun π : Equiv.Perm G => (π x, π x'))
  have hN : (1 : ℝ) < Fintype.card G := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨x, x', hx⟩
  have hrow : ∀ y : G, ∑ y' : G, (if y = y' then (0 : ℝ) else c) =
      ((Fintype.card G : ℝ) - 1) * c := by
    intro y
    have : ∀ y' : G, (if y = y' then (0 : ℝ) else c) = c - if y = y' then c else 0 := by
      intro y'; split_ifs <;> simp
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  change ∑ p, L p = 1 at hsum
  simp_rw [hL, Fintype.sum_prod_type, hrow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hc : c = 1 / ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) := by
    have : (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) ≠ 0 := by
      have : (0 : ℝ) < Fintype.card G - 1 := by linarith
      positivity
    field_simp
    linarith
  funext p
  rw [hL, hc]
  rfl

/-- Under condition (★), the cipher with `r + 1` rounds is pairwise independent with error
`1 / 2 * √((N - 2) / N ^ r)`. The statement compares the law of the two outputs with the law
of `(π x, π x')` for a uniform random permutation `π`. -/
theorem almost_pairwise_independent (P : Equiv.Perm G) (hP : Star P) (r : ℕ) {x x' : G}
    (hx : x ≠ x') :
    tv (law fun K : Fin (r + 1) → G => (cipher P (r + 1) K x, cipher P (r + 1) K x'))
        (law fun π : Equiv.Perm G => (π x, π x')) ≤
      1 / 2 * Real.sqrt (((Fintype.card G : ℝ) - 2) / (Fintype.card G : ℝ) ^ r) := by
  rw [law_randomPerm_pair hx]
  exact tv_pair_le P hP r hx

end KeyAlternating
