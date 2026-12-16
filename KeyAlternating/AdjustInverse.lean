import KeyAlternating.ReversePairs

/-!
# Adjusting the inverse correlations

The inverse swaps preserve the two forward signs and exclude the forbidden gap.
Each swap changes only one inverse correlation.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

def Keeps (X : K → ℝ) (e : K) (A B : Tag K) : Prop :=
  B.Gap e ∧ X ∘ B.F = X ∘ A.F ∧ B.τ = A.τ

lemma inverse_step {t : ℝ} (he : e ≠ 0) (f : Flat e X (X ∘ A.rev.F) A.rev.τ t)
    (big : 1200*t+256 < r) (g : Keeps X e D A) :
    CanTune (Keeps X e D) (invError X e s) A := by
  intro i
  let d := direction (invError X e s A i)
  obtain ⟨a,b,c,u,v,w,ha,hb,hc,hu,hv,hw,p⟩ := inverse_patterns i d (dir_abs _)
  have one : |(1:ℝ)| = 1 := abs_one
  obtain ⟨x,_,hx,fx,fx',tx,tx'⟩ := pick f big one one hb one hv ∅ (by simp)
  obtain ⟨y,out,hy,fy,fy',ty,ty'⟩ := pick f big one ha hc hu hw
    (A.rev.avoid e x) (avoid_small _ _ _)
  have ne : x ≠ y := by intro h; apply out; simp [avoid,h]
  have hd : y ≠ x+e := by intro h; apply out; simp [avoid,h]
  let B := A.reassign x y
  have err (j : Fin 3) : invError X e s B j =
      invError X e s A j - (if i=j then 8*d else 0) := by
    rw [reassign_error he ne hd,← p j]
    change _ - 2*(coord j (X (A.rev.F x)) (A.rev.τ x)-coord j (X (A.rev.F y)) (A.rev.τ y))*
      (coord j (X (A.rev.F (x+e))) (A.rev.τ (x+e))-coord j (X (A.rev.F (y+e))) (A.rev.τ (y+e))) = _
    rw [fx,fy,tx,ty,fx',fy',tx',ty']
  have step : |invError X e s B i| ≤ max 8 (|invError X e s A i|-1) := by
    rw [err,ite_eq_left rfl]
    exact move _ _ (by norm_num) (by norm_num)
  refine ⟨B,reassign_near _ _ _,⟨reassign_gap he g.1 out,
    (reassign_sign (hx.trans hy.symm)).trans g.2.1,g.2.2⟩,step,?_⟩
  intro j
  by_cases eq : i=j
  · subst j; exact weaken step
  rw [err,ite_eq_right eq,sub_zero]
  exact le_max_right _ _

theorem adjust_inverse {t : ℝ} (he : e ≠ 0) (hs : 1 ≤ s) (ht : s ≤ t) (hx : Sign X)
    (f : Flat e X (X ∘ A.rev.F) A.rev.τ t) (big : 1200*budget t+256 < r) (g : A.Gap e) :
    ∃ B m, A.Near B m ∧ t+m ≤ budget t ∧ Keeps X e A B ∧ ∀ i, |invError X e s B i| ≤ 8 := by
  refine tune _ _ (by simp) ⟨g,rfl,rfl⟩ (hs.trans ht) (inv_start (by linarith) ht hx f) ?_
  exact fun _ _ h u => inverse_step he (h.rev.flat f) (by linarith)

end Tag
end KeyAlternating.Fast
