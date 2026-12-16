import KeyAlternating.AdjustC

/-!
# Reassigning the endpoints of inverse pairs

Swapping two images of the same sign preserves the forward sums.
The signs on both endpoints determine how the inverse correlations change.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

noncomputable def coord (i : Fin 3) (b u : ℝ) : ℝ :=
  if i=0 then b else if i=1 then u else b*u

noncomputable def endpoint (X : K → ℝ) (A : Tag K) (i : Fin 3) (z : K) :=
  coord i (X (A.F.symm z)) (A.τ (A.F.symm z))

noncomputable def invError (X : K → ℝ) (e : K) (s : ℝ) (A : Tag K) (i : Fin 3) :=
  corr e (endpoint X A i) + if i=0 then 0 else s/2

lemma inv_start {t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hx : Sign X)
    (f : Flat e X (X ∘ A.rev.F) A.rev.τ t) (i : Fin 3) : |invError X e s A i| ≤ 1201*t := by
  let w : Test := fun _ b c u v => coord i b u * coord i c v
  have hw : Balanced w := by
    constructor
    · intro j
      fin_cases i <;> norm_num [value,w,coord,abs_mul,pm_abs]
    · fin_cases i <;> norm_num [Signs,Fintype.sum_prod_type,Fintype.sum_bool,value,w,coord,pm]
  have u : |corr e (endpoint X A i)| ≤ 1200*t :=
    f.sum hx (sign_comp X hx A.rev.F) A.rev.sign w hw
  unfold invError
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp u]

def reassign (A : Tag K) (x y : K) : Tag K :=
  ⟨A.F.trans (Equiv.swap x y),A.τ,A.sign⟩

lemma reassign_near (A : Tag K) (x y : K) : A.Near (A.reassign x y) 2 := by
  refine ⟨{A.F.symm x,A.F.symm y},(card_insert_le _ _).trans (by simp),?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton,not_or] at hz
  have h₁ : A.F z ≠ x := mt A.F.eq_symm_apply.mpr hz.1
  have h₂ : A.F z ≠ y := mt A.F.eq_symm_apply.mpr hz.2
  simp [reassign,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma reassign_sign {x y : K} (h : X x = X y) :
    X ∘ (A.reassign x y).F = X ∘ A.F := by
  funext z
  simp only [Function.comp_apply,reassign,Equiv.trans_apply]
  by_cases h₁ : A.F z = x
  · rw [h₁,Equiv.swap_apply_left,h]
  by_cases h₂ : A.F z = y
  · rw [h₂,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma reassign_gap (he : e ≠ 0) (hg : A.Gap e) {x y : K} (hy : y ∉ A.rev.avoid e x) :
    (A.reassign x y).Gap e := (hg.rev.swap he hy).rev

lemma reassign_error (he : e ≠ 0) {x y : K} (hne : x ≠ y) (hd : y ≠ x+e) (i : Fin 3) :
    invError X e s (A.reassign x y) i = invError X e s A i -
      2*(endpoint X A i x-endpoint X A i y)*(endpoint X A i (x+e)-endpoint X A i (y+e)) := by
  have h : endpoint X (A.reassign x y) i = endpoint X A i ∘ Equiv.swap x y := rfl
  unfold invError
  rw [h,corr_swap he _ hne hd]
  ring

/-- These two endpoint patterns isolate the selected coordinate. -/
lemma inverse_patterns (i : Fin 3) (d : ℝ) (hd : |d| = 1) :
    ∃ a b c u v w : ℝ, |a|=1 ∧ |b|=1 ∧ |c|=1 ∧ |u|=1 ∧ |v|=1 ∧ |w|=1 ∧
      ∀ j, 2*(coord j 1 1-coord j a u)*(coord j b v-coord j c w) =
        if i=j then 8*d else 0 := by
  fin_cases i
  · refine ⟨-1,d,-d,1,1,-1,by norm_num,hd,by rwa [abs_neg],abs_one,abs_one,by norm_num,?_⟩
    intro j; fin_cases j <;> norm_num [coord]
    ring
  · refine ⟨1,1,-1,-1,d,-d,abs_one,abs_one,by norm_num,by norm_num,hd,by rwa [abs_neg],?_⟩
    intro j; fin_cases j <;> norm_num [coord]
    ring
  · refine ⟨-1,1,1,1,d,-d,by norm_num,abs_one,abs_one,abs_one,hd,by rwa [abs_neg],?_⟩
    intro j; fin_cases j <;> norm_num [coord]
    ring

end Tag
end KeyAlternating.Fast
