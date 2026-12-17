import KeyAlternating.PatternFibers

/-!
# Signs indexed by a bit
-/

namespace KeyAlternating.Fast

noncomputable def pm (i : Bool) : ℝ := if i then -1 else 1

lemma pm_abs (i : Bool) : |pm i| = 1 := by cases i <;> norm_num [pm]

lemma pm_cases {x : ℝ} (hx : |x| = 1) : ∃ i, pm i = x := by
  have eq : x^2 = (1:ℝ)^2 := by rw [← sq_abs x,hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

lemma pm_eq (i j : Bool) : pm i = pm j ↔ i = j := by
  cases i <;> cases j <;> norm_num [pm]

def Sign {K : Type*} (f : K → ℝ) : Prop := ∀ x, |f x| = 1

end KeyAlternating.Fast
