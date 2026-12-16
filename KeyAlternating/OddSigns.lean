import KeyAlternating.AdjustInverse
import KeyAlternating.AdjustBit

/-!
# Choosing the two signs in odd dimension

The adjustment stages preserve the estimates from the preceding stages.
The bound on the total number of changed sites is linear in the square root of the word count.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

/-- The tolerances before we combine the groups of bit sums. -/
structure Ready (X : K → ℝ) (e : K) (s : ℝ) (A : Tag K) : Prop where
  gap : A.Gap e
  tag : ∀ i, |cError X e s A i| ≤ 8
  bit : ∀ i, |bitError X e s A i| ≤ 8
  inv : ∀ i, |invError X e s A i| ≤ 8

theorem prepare (he : e ≠ 0) (hx : Sign X) (hs : 1 ≤ s)
    (big : 10^18*s < r) (bad : #{x | A.F x + A.F (x+e) = e} ≤ 4)
    (f : Flat e X (X ∘ A.F) A.τ s) (g : Flat e X (X ∘ A.rev.F) A.rev.τ s) :
    ∃ B m, A.Near B m ∧ (m:ℝ) ≤ 10^14*s ∧ Ready X e s B := by
  obtain ⟨B,hB,gap⟩ := remove_gap he f bad (by push_cast; linarith)
  obtain ⟨C,u,hC,uc,gc,c⟩ := adjust_c he hs (le_add_of_nonneg_right (by positivity)) hx (hB.flat f)
    (by unfold budget; push_cast; linarith) gap
  have hAC := hB.trans hC
  obtain ⟨D,v,hD,vd,eq,t⟩ := adjust_bit he hs (le_add_of_nonneg_right (by positivity)) hx (hAC.flat f)
    (by unfold budget at *; push_cast at *; linarith)
  have hAD := hAC.trans hD
  have gd : D.Gap e := by unfold Gap; rw [eq]; exact gc
  obtain ⟨E,w,hE,we,keep,inv⟩ := adjust_inverse he hs (le_add_of_nonneg_right (by positivity)) hx (hAD.rev.flat g)
    (by unfold budget at *; push_cast at *; linarith) gd
  have same (x : K) : X (E.F x) = X (D.F x) := congrFun keep.2.1 x
  refine ⟨E,_,hAD.trans hE,?_,keep.1,?_,?_,inv⟩
  · unfold budget at uc vd we
    push_cast at uc vd we ⊢
    linarith
  · intro i
    simp only [cError,keep.2.1,same,eq]
    exact c i
  · intro i
    simp only [bitError,bitSum,same,keep.2.2]
    exact t i

include hK hn in
/-- The changes affect at most a constant times the square root of the word count. -/
theorem odd_signs (he : e ≠ 0) (hs : 10^18 < s) (hsq : s^2 = r) :
    ∃ (A : Tag K) (S : Finset K) (a γ : K), a ≠ 0 ∧ γ ≠ 0 ∧ (#S:ℝ) ≤ 10^14*s ∧
      (∀ x, x ∉ S → A.F x = a*x⁻¹ ∧ A.τ x = cubic hK γ x) ∧
      Ready (phase hK e id) e s A := by
  have h₁ : 1 ≤ s := by linarith
  have big : 10^18*s < r := by nlinarith
  obtain ⟨a,γ,ha,hγ,f,g⟩ := initial_odd hK hn he (by linarith : 0 < s) hsq (by linarith)
  let A : Tag K := ⟨scaledInv ha,cubic hK γ,fun x => by
    simp only [cubic,Even.psi,chi]; split_ifs <;> norm_num⟩
  have bad : #{x | A.F x + A.F (x+e) = e} ≤ 4 := scaled_count hK hn ha he e
  obtain ⟨B,m,⟨S,hS,same⟩,le,ready⟩ := prepare he (phase_abs hK e id) h₁ big bad f g
  exact ⟨B,S,a,γ,ha,hγ,le_trans (by exact_mod_cast hS) le,same,ready⟩

end Tag
end KeyAlternating.Fast
