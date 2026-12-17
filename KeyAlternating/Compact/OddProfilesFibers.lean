import KeyAlternating.Compact.OddProfilesDefs

/-!
# Fibers for the three cubic phases

Every sum involving the reverse partner has a single denominator. Clearing it
gives a polynomial that takes the value one at the pole, independently of the
two other terms and the prescribed fiber value.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

open Polynomial in
private lemma few_partner_cube (a b : K) :
    Few (fun x => a*x^3 + b*(x+1)^3 + (partner K x)^3) := by
  intro t
  let f : K[X] := (C a * X^3 + C b * (X+1)^3 - C t) * (X+1)^3 + X^3
  have hf : f ≠ 0 := by
    have h : f.eval 1 = 1 := by simp [f, CharTwo.add_self_eq_zero]
    intro bad
    simp [bad] at h
  have deg : f.natDegree ≤ 6 := by unfold f; compute_degree!
  let S := f.roots.toFinset
  have size : #S ≤ 6 := (Multiset.toFinset_card_le _).trans ((card_roots' f).trans deg)
  refine le_trans (card_le_card (t := insert 0 (insert 1 S)) ?_) ?_
  · intro x hx
    simp only [mem_insert]
    by_cases hx₀ : x = 0
    · exact Or.inl hx₀
    by_cases hx₁ : x = 1
    · exact Or.inr (Or.inl hx₁)
    refine Or.inr (Or.inr ?_)
    have hd : x + 1 ≠ 0 := by rwa [← CharTwo.sub_eq_add, sub_ne_zero]
    have hp : partner K x = x / (x+1) := by
      rw [partner_apply, ← inv_div, add_div, div_self hx₀, one_div, add_comm]
    have h : a*x^3 + b*(x+1)^3 + (partner K x)^3 = t := (mem_filter.mp hx).2
    rw [hp, div_pow] at h
    unfold S
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot]
    simp only [f, eval_add, eval_mul,
      eval_sub, eval_pow, eval_X, eval_one, eval_C, ← h]
    field_simp
    ring
  · have h₀ := card_insert_le 0 (insert 1 S)
    have h₁ := card_insert_le 1 S
    omega

/-- The seven nonempty subset sums of the cubic arguments. -/
def frequencies (K : Type*) [Field K] : Fin 7 → K → K :=
  let p := fun x : K => x^3
  let q := fun x : K => (x+1)^3
  let u := fun x : K => (partner K x)^3
  ![p, q, u, p+q, p+u, q+u, p+q+u]

theorem few_frequencies [Module (ZMod 2) K] (i : Fin 7) : Few (frequencies K i) := by
  fin_cases i
  · exact few_cubes (Equiv.refl K)
  · exact few_cubes (Equiv.addRight (1 : K))
  · exact few_cubes (partner K)
  · exact few_forward (one_ne_zero : (1 : K) ≠ 0)
  · change Few (fun x : K => x^3 + (partner K x)^3)
    simpa only [one_mul, zero_mul, add_zero] using few_partner_cube (1 : K) 0
  · change Few (fun x : K => (x+1)^3 + (partner K x)^3)
    simpa only [one_mul, zero_mul, zero_add] using few_partner_cube (0 : K) 1
  · change Few (fun x : K => x^3 + (x+1)^3 + (partner K x)^3)
    simpa only [one_mul] using few_partner_cube (1 : K) 1

end KeyAlternating.CompactOdd
