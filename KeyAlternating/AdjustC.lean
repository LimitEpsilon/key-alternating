import KeyAlternating.Tune
import KeyAlternating.LocalChanges

/-!
# Adjusting the two sums of the tag sign

One swap changes the correlation with the input sign by four.
The same swap changes the autocorrelation by eight in either direction.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

noncomputable def cError (X : K → ℝ) (e : K) (s : ℝ) (A : Tag K) (i : Bool) :=
  (if i then corr e (X ∘ A.F) else ∑ x, X x * X (A.F x)) - s

lemma weaken {a b : ℝ} (h : |a| ≤ max 8 (|b|-1)) : |a| ≤ max 8 |b| :=
  h.trans (max_le_max le_rfl (by linarith))

lemma c_step {t : ℝ} (he : e ≠ 0) (f : Flat e X (X ∘ A.F) A.τ t)
    (big : 1200*t+256 < r) (g : A.Gap e) :
    CanTune (fun B => B.Gap e) (cError X e s) A := by
  let a := direction (cError X e s A false)
  let b := direction (cError X e s A true)
  have ha : |a| = 1 := dir_abs _
  have hb : |b| = 1 := dir_abs _
  have one : |(1:ℝ)| = 1 := abs_one
  obtain ⟨x,_,hx,fx,fx',_⟩ := pick f big ha one hb one one ∅ (by simp)
  obtain ⟨y,hy,hy',fy,fy',_⟩ := pick f big (show |-a| = 1 by rwa [abs_neg])
    (show |(-1:ℝ)| = 1 by norm_num) (show |-b| = 1 by rwa [abs_neg]) one one
    (A.avoid e x) (avoid_small _ _ _)
  have ne : x ≠ y := fun h => by rw [h] at fx; linarith
  have hd : y ≠ x+e := by intro h; apply hy; simp [avoid,h]
  let B := A.swap x y
  have eq (i : Bool) : |cError X e s B i| ≤ max 8 (|cError X e s A i|-1) := by
    cases i
    · have d := sum_two (fun z => X z * X (A.F z)) (fun z => X z * X (B.F z)) ne
        (fun z h₁ h₂ => by simp [B,swap,Equiv.swap_apply_of_ne_of_ne h₁ h₂])
      have z : cError X e s B false = cError X e s A false - 4*a := by
        simp only [cError,Bool.false_eq_true,ite_false,d]
        simp only [B,swap,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
          hx,fx,hy',fy]
        ring
      rw [z]
      exact move _ _ (by norm_num) (by norm_num)
    · have z : cError X e s B true = cError X e s A true - 8*b := by
        change corr e ((X ∘ A.F) ∘ Equiv.swap x y)-s = corr e (X ∘ A.F)-s-8*b
        rw [corr_swap he _ ne hd]
        simp only [Function.comp_apply,fx,fy,fx',fy']
        ring
      rw [z]
      exact move _ _ (by norm_num) (by norm_num)
  exact fun i => ⟨B,swap_near _ _ _,g.swap he hy,eq i,fun j => weaken (eq j)⟩

lemma sign_comp (X : K → ℝ) (hx : Sign X) (F : Equiv.Perm K) :
    Sign (X ∘ F) := fun _ => hx _

lemma c_start {t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hx : Sign X)
    (f : Flat e X (X ∘ A.F) A.τ t) (i : Bool) : |cError X e s A i| ≤ 1201*t := by
  let w : Test := fun a b c _ _ => if i then b*c else a*b
  have hw : Balanced w := by
    constructor
    · intro j
      cases i <;> simp [value,w,abs_mul,pm_abs]
    · cases i <;> norm_num [Signs,Fintype.sum_prod_type,Fintype.sum_bool,value,w,pm]
  have u := f.sum hx (sign_comp X hx A.F) A.sign w hw
  cases i <;> simp only [w,cError,corr,Function.comp_apply,Bool.false_eq_true,ite_false,ite_true]
    at u ⊢ <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp u]

theorem adjust_c {t : ℝ} (he : e ≠ 0) (hs : 1 ≤ s) (ht : s ≤ t) (hx : Sign X)
    (f : Flat e X (X ∘ A.F) A.τ t) (big : 1200*budget t+256 < r) (g : A.Gap e) :
    ∃ B m, A.Near B m ∧ t+m ≤ budget t ∧ B.Gap e ∧ ∀ i, |cError X e s B i| ≤ 8 := by
  refine tune _ _ (by simp) g (hs.trans ht) (c_start (by linarith) ht hx f) ?_
  exact fun _ _ h u => c_step he (h.flat f) (by linarith)

end Tag
end KeyAlternating.Fast
