import KeyAlternating.AdjustC

/-!
# Grouping the bit sums

The four sums of the bit sign split by the input and output signs.
The two correlations split by the product of the output signs on a pair.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

abbrev GroupIndex := (Bool × Bool) ⊕ Bool

noncomputable def bitTest (i : GroupIndex) : Test :=
  match i with
  | .inl j => fun a b _ u _ => if a=pm j.1 ∧ b=pm j.2 then u else 0
  | .inr k => fun _ b c u v => if b*c=pm k then u*v else 0

noncomputable def bitGoal (s : ℝ) (i : GroupIndex) :=
  match i with
  | .inl j => if j=(false,false) then s else 0
  | .inr k => if k=false then s else 0

noncomputable def bitSum (X : K → ℝ) (e : K) (A : Tag K) (i : GroupIndex) :=
  ∑ z, bitTest i (X z) (X (A.F z)) (X (A.F (z+e))) (A.τ z) (A.τ (z+e))

noncomputable def bitError (X : K → ℝ) (e : K) (s : ℝ) (A : Tag K) (i : GroupIndex) :=
  bitSum X e A i - bitGoal s i

lemma balanced_bit (i : GroupIndex) : Balanced (bitTest i) := by
  constructor
  · intro j
    cases i <;> simp only [value,bitTest] <;> split_ifs <;> simp [abs_mul,pm_abs]
  · rcases i with ⟨a,b⟩ | c
    · cases a <;> cases b <;>
        norm_num [Signs,Fintype.sum_prod_type,Fintype.sum_bool,value,bitTest,pm]
    · cases c <;> norm_num [Signs,Fintype.sum_prod_type,Fintype.sum_bool,value,bitTest,pm]

lemma bit_start {t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hx : Sign X)
    (f : Flat e X (X ∘ A.F) A.τ t) (i : GroupIndex) : |bitError X e s A i| ≤ 1201*t := by
  have u : |bitSum X e A i| ≤ 1200*t := f.sum hx (sign_comp X hx A.F) A.sign _ (balanced_bit i)
  have h : |bitGoal s i| ≤ t := by
    cases i <;> simp only [bitGoal] <;> split_ifs <;> simp [abs_of_nonneg hs,ht,hs.trans ht]
  exact (abs_sub _ _).trans (by linarith)

noncomputable def flip (A : Tag K) (x : K) : Tag K :=
  ⟨A.F,fun z => if z=x then -A.τ z else A.τ z,fun z => by by_cases h : z=x <;> simp [h,A.sign _]⟩

lemma flip_near (A : Tag K) (x : K) : A.Near (A.flip x) 2 := by
  refine ⟨{x},by simp,?_⟩
  intro z hz
  simp only [mem_singleton] at hz
  simp [flip,hz]

lemma flip_left (x : K) (i : Bool × Bool) :
    bitError X e s (A.flip x) (.inl i) = bitError X e s A (.inl i) -
      (if X x = pm i.1 ∧ X (A.F x) = pm i.2 then 2*A.τ x else 0) := by
  let w := fun (D : Tag K) z => if X z=pm i.1 ∧ X (A.F z)=pm i.2 then D.τ z else 0
  have heq (z : K) : w (A.flip x) z = w A z - (if z=x then 2*w A x else 0) := by
    by_cases h : z=x
    · subst z
      simp only [w,flip,ite_true]
      split_ifs <;> ring
    · simp [w,flip,h]
  change (∑ z, w (A.flip x) z) - _ = (∑ z, w A z) - _ - _
  simp_rw [heq]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  unfold w
  split_ifs <;> ring

lemma flip_right (he : e ≠ 0) (x : K) (i : Bool) :
    bitError X e s (A.flip x) (.inr i) = bitError X e s A (.inr i) -
      (if X (A.F x)*X (A.F (x+e)) = pm i then 4*(A.τ x*A.τ (x+e)) else 0) := by
  let w := fun (D : Tag K) z => if X (A.F z)*X (A.F (z+e))=pm i then D.τ z*D.τ (z+e) else 0
  have ne : x+e ≠ x := by simpa using he
  have h := sum_two (w A) (w (A.flip x)) ne.symm (fun z h₁ h₂ => by
    simp [w,flip,h₁,show z+e ≠ x from mt plus_eq.mp h₂])
  change (∑ z, w (A.flip x) z) - _ = (∑ z, w A z) - _ - _
  rw [h]
  simp only [w,flip,twice,ite_true,ite_eq_right ne,mul_comm (X (A.F (x+e))) (X (A.F x))]
  split_ifs <;> ring

end Tag
end KeyAlternating.Fast
