import KeyAlternating.OddSigns

/-!
# Combining the groups of bit sums

Four groups determine each Walsh coefficient.
Two groups determine each forward autocorrelation.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

lemma weighted {J : Type} [Fintype J] [DecidableEq J] (w f : J → ℝ) (j₀ : J)
    (hw : ∀ j, |w j| = 1) (h₀ : w j₀ = 1)
    (hf : ∀ j, |f j - (if j=j₀ then s else 0)| ≤ 8) :
    |(∑ j, w j * f j) - s| ≤ (Fintype.card J:ℝ)*8 := by
  have pt (j : J) : |w j * (f j - (if j=j₀ then s else 0))| ≤ 8 := by
    rw [abs_mul, hw, one_mul]
    exact hf j
  have h := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun j _ => pt j)
  simpa [mul_sub,sum_sub_distrib,mul_ite,h₀] using h

lemma Ready.amplitudes (h : Ready X e s A) (hx : Sign X) (w : ℝ → ℝ → ℝ)
    (hw : ∀ a b, |a| = 1 → |b| = 1 → |w a b| = 1) (h₀ : w 1 1 = 1) :
    |(∑ x, A.τ x * w (X x) (X (A.F x))) - s| ≤ 32 := by
  let W := fun i : Bool × Bool => w (pm i.1) (pm i.2)
  have u := weighted (s := s) W (fun i => bitSum X e A (.inl i)) (false,false)
    (fun i => hw _ _ (pm_abs _) (pm_abs _)) h₀ (fun i => h.bit (.inl i))
  have eq (x : K) : (∑ i : Bool × Bool, W i *
      bitTest (.inl i) (X x) (X (A.F x)) (X (A.F (x+e))) (A.τ x) (A.τ (x+e))) =
      A.τ x * w (X x) (X (A.F x)) := by
    obtain ⟨a,ha⟩ := pm_cases (hx x)
    obtain ⟨b,hb⟩ := pm_cases (hx (A.F x))
    rw [sum_eq_single (a,b)]
    · simp [W,bitTest,ha,hb,mul_comm]
    · rintro ⟨i,j⟩ _ hij
      simp only [bitTest,← ha,← hb,pm_eq]
      have ne : ¬(a=i ∧ b=j) := by rintro ⟨rfl,rfl⟩; contradiction
      rw [ite_eq_right ne,mul_zero]
    · simp
  simp only [bitSum,mul_sum] at u
  rw [sum_comm] at u
  simp only [eq] at u
  norm_num at u
  exact u

lemma Ready.correlations (h : Ready X e s A) (hx : Sign X) (w : ℝ → ℝ)
    (hw : ∀ a, |a| = 1 → |w a| = 1) (h₀ : w 1 = 1) :
    |(∑ x, (A.τ x * A.τ (x+e)) * w (X (A.F x)*X (A.F (x+e)))) - s| ≤ 32 := by
  let W := fun i => w (pm i)
  have u := weighted (s := s) W (fun i => bitSum X e A (.inr i)) false
    (fun i => hw _ (pm_abs _)) h₀ (fun i => h.bit (.inr i))
  have eq (x : K) : (∑ i, W i *
      bitTest (.inr i) (X x) (X (A.F x)) (X (A.F (x+e))) (A.τ x) (A.τ (x+e))) =
      (A.τ x * A.τ (x+e)) * w (X (A.F x)*X (A.F (x+e))) := by
    obtain ⟨a,ha⟩ := pm_cases (show |X (A.F x)*X (A.F (x+e))| = 1 by simp [abs_mul,hx _])
    rw [sum_eq_single a]
    · simp [W,bitTest,ha,mul_comm]
    · intro i _ hi
      simp [bitTest,← ha,pm_eq,Ne.symm hi]
    · simp
  simp only [bitSum,mul_sum] at u
  rw [sum_comm] at u
  simp only [eq] at u
  norm_num at u
  exact u.trans (by norm_num : (16:ℝ) ≤ 32)

end Tag
end KeyAlternating.Fast
