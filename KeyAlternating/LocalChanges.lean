import KeyAlternating.TagGap

/-!
# Effects of a change on a sum

A swap changes two terms of a weighted sum.
In an autocorrelation each affected pair contributes twice.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

lemma sum_two (f g : K → ℝ) {x y : K} (hne : x ≠ y)
    (h : ∀ z, z ≠ x → z ≠ y → g z = f z) :
    ∑ z, g z = (∑ z, f z) + (g x-f x) + (g y-f y) := by
  have eq (z : K) : g z = f z + (if z=x then g x-f x else 0) +
      (if z=y then g y-f y else 0) := by
    by_cases h₁ : z=x
    · rw [h₁,ite_eq_left rfl,ite_eq_right hne]; ring
    by_cases h₂ : z=y
    · rw [h₂,ite_eq_left rfl,ite_eq_right hne.symm]; ring
    simp [h₁,h₂,h z h₁ h₂]
  rw [sum_congr rfl fun z _ => eq z]
  simp [sum_add_distrib]

noncomputable def corr (e : K) (f : K → ℝ) := ∑ z, f z * f (z+e)

/-- Only the partners of the two swapped sites enter the change in the correlation. -/
lemma corr_swap (he : e ≠ 0) (f : K → ℝ) {x y : K} (hne : x ≠ y) (hd : y ≠ x+e) :
    corr e (f ∘ Equiv.swap x y) = corr e f - 2*(f x-f y)*(f (x+e)-f (y+e)) := by
  let g := f ∘ Equiv.swap x y
  have off (z : K) (h₁ : z ≠ x) (h₂ : z ≠ y) : g z = f z := by
    simp [g,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have same (z : K) : (g z-f z)*g (z+e) = (g z-f z)*f (z+e) := by
    by_cases h₁ : z=x
    · rw [h₁,off _ (by simpa using he) hd.symm]
    by_cases h₂ : z=y
    · rw [h₂,off _ (mt plus_eq.mp hd) (by simpa using he)]
    rw [off _ h₁ h₂,sub_self,zero_mul,zero_mul]
  let w := fun z => (g z-f z)*f (z+e)
  have point (z : K) : g z*g (z+e) = f z*f (z+e)+w z+w (z+e) := by
    unfold w
    rw [twice,← same]
    ring
  have t : ∑ z, w (z+e) = ∑ z, w z := Equiv.sum_comp (Equiv.addRight e) w
  have d := sum_two (fun _ => 0) w hne (fun z h₁ h₂ => by simp [w,off _ h₁ h₂])
  simp [w,g] at d
  change ∑ z, g z*g (z+e) = _
  simp only [point,sum_add_distrib,t]
  change (∑ z, f z*f (z+e)) + (∑ z, w z) + (∑ z, w z) = _
  unfold corr
  change (∑ z, w z) = _ at d
  rw [d]
  ring

end Tag
end KeyAlternating.Fast
