import KeyAlternating.InitialOdd

/-!
# Sign sums from the pattern counts

Each function of the five signs has a sum over the 32 patterns.
When the uniform mean is zero, the errors in the counts bound this sum.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

abbrev Signs := Bool × Bool × Bool × Bool × Bool
abbrev Test := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

noncomputable def value (w : Test) (j : Signs) :=
  w (pm j.1) (pm j.2.1) (pm j.2.2.1) (pm j.2.2.2.1) (pm j.2.2.2.2)

def Balanced (w : Test) : Prop := (∀ j, |value w j| ≤ 1) ∧ ∑ j, value w j = 0

variable {e : K} {X C τ : K → ℝ} {s : ℝ}

lemma pm_eq (i j : Bool) : pm i = pm j ↔ i = j := by
  cases i <;> cases j <;> norm_num [pm]

lemma mem_pattern (x : K) (i j k u v : Bool) :
    x ∈ patternSet e X C τ i j k u v ↔
      ((X x = pm i ∧ C x = pm j ∧ C (x+e) = pm k) ∧ τ x = pm u ∧ τ (x+e) = pm v) := by
  simp [patternSet,splitPair,tripleSet,halfSet]

def Sign (f : K → ℝ) : Prop := ∀ x, |f x| = 1

theorem Flat.sum (h : Flat e X C τ s) (hx : Sign X) (hc : Sign C) (ht : Sign τ)
    (w : Test) (hw : Balanced w) :
    |∑ x, w (X x) (C x) (C (x+e)) (τ x) (τ (x+e))| ≤ 1200*s := by
  let S := fun j : Signs => patternSet e X C τ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2
  have one (x : K) : (∑ j, if x ∈ S j then value w j else 0) =
      w (X x) (C x) (C (x+e)) (τ x) (τ (x+e)) := by
    obtain ⟨i,hi⟩ := pm_cases (hx x)
    obtain ⟨j,hj⟩ := pm_cases (hc x)
    obtain ⟨k,hk⟩ := pm_cases (hc (x+e))
    obtain ⟨u,hu⟩ := pm_cases (ht x)
    obtain ⟨v,hv⟩ := pm_cases (ht (x+e))
    rw [sum_eq_single (i,j,k,u,v)]
    · simp [S,mem_pattern,value,hi,hj,hk,hu,hv]
    · rintro ⟨i',j',k',u',v'⟩ _ hn
      rw [ite_eq_right]
      simp only [S,mem_pattern,← hi,← hj,← hk,← hu,← hv,pm_eq]
      rintro ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
      exact hn rfl
    · simp
  have bound (j : Signs) : |(32*(#(S j):ℝ) - r)*value w j| ≤ 1200*s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw.1 j)).trans (h _ _ _ _ _)
  have q := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun j _ => bound j))
  have eq (j : Signs) : ∑ x, (if x ∈ S j then value w j else 0) =
      (#(S j):ℝ) * value w j := by simp
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hw.2,mul_zero,sub_zero,
    sum_const,card_univ,nsmul_eq_mul,abs_mul] at q
  norm_num [Signs] at q
  simp_rw [← one]
  rw [sum_comm]
  simp_rw [eq]
  linarith

end KeyAlternating.Fast
