import KeyAlternating.EditSpace
import KeyAlternating.InverseNorm
import KeyAlternating.EditNorm
import KeyAlternating.SymmetricRate
import KeyAlternating.SupportTV

/-!
# A near-optimal involution at every large width

Starting with inversion, remove transpositions meeting a small subspace.
Stop as soon as the scaled norm reaches 1 + 2/n. A single edit bounds the
overshoot. The same permutation works for the one-step comparison against
any heavy row, and for the lower bound at every later step.
-/

open Finset

namespace KeyAlternating.Even

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : 10 ≤ n)
local notation "N" => (Fintype.card K : ℝ)
local notation "H" => (Real.sqrt N)
local notation "I" => (invPerm K)

include hK hn

omit [Field K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K] in
lemma width_lt_sqrt : (n:ℝ) < H := by
  have h : n^2 < 2^n := by
    clear hK
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul hn hn]
  rw [Real.lt_sqrt (by positivity),hK]
  exact_mod_cast h

/-- The transposition crossing, keeping track of the support of the edits. -/
theorem near_involution :
    ∃ A : Equiv.Perm K, A.symm = A ∧
      1+2/(n:ℝ) ≤ H * poweredNorm A 1 ∧ H * poweredNorm A 1 ≤ 1+2/(n:ℝ)+8/H ∧
      ∃ S : Finset K, (#S:ℝ) ≤ 6*H ∧ ∀ x, x ∉ S → A x = x⁻¹ := by
  have h10 : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hlt := width_lt_sqrt hK hn
  have hN : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hp : 0 < H := by positivity
  have ht : 0 < (n:ℝ) := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ N by positivity)
  have scale (x : ℝ) : H * (x/N) = x/H := by
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) hp.ne']
    nlinarith [congrArg (x * ·) hsq]
  obtain ⟨W,lo,hi,a,ha,closed⟩ := edit_space hK (by omega)
  let B := fun R : Equiv.Perm K => 1+2/(n:ℝ) ≤ H * poweredNorm R 1
  have start : ¬ B I := by
    apply not_le.mpr
    refine (mul_le_mul_of_nonneg_left (inv_norm_le hK (by omega)) hp.le).trans_lt ?_
    rw [scale,add_div,div_self hp.ne']
    exact add_lt_add_right (div_lt_div_of_pos_left (by norm_num) ht hlt) _
  have finish (R : Equiv.Perm K) (fixed : ∀ x ∈ W, R x = x) : B R := by
    have big : 2*H ≤ (ddt R a a : ℝ) :=
      lo.trans (by exact_mod_cast ddt_fixed R W fixed closed)
    have diag := (le_abs_self _).trans (entry_le_poweredNorm R hN 1 ha a)
    have step : diffLaw R 1 a a = kernel R a a := by simp [diffLaw,ite_mul]
    rw [step,kernel_eq,unifNZ,ite_eq_right ha] at diag
    refine le_trans ?_ (mul_le_mul_of_nonneg_left diag hp.le)
    rw [mul_sub,scale,← mul_div_assoc,mul_one]
    have b₁ : (2:ℝ) ≤ (ddt R a a:ℝ) / H := (le_div_iff₀ hp).mpr big
    have b₂ : H / (N-1) ≤ 1/2 := by
      have sz : 2*H ≤ N-1 := by nlinarith [sq_nonneg (H-2)]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have b₃ : 2/(n:ℝ) ≤ 1/2 := by rw [div_le_iff₀ ht]; linarith
    linarith
  obtain ⟨A,R,_,inv,under,crossed,off,T,size,agree⟩ :=
    fix_crossing I (fun x => inv_inv x) W B start finish
  have small : (#T : ℝ) ≤ 2 := by exact_mod_cast size
  have inc := poweredNorm_edit_le R A T (fun x hx => (agree x hx).symm)
  have inc' := mul_le_mul_of_nonneg_left inc hp.le
  rw [mul_add,scale] at inc'
  have h₈ : 4*(#T : ℝ)/H ≤ 8/H := div_le_div_of_nonneg_right (by linarith) hp.le
  have prev : H * poweredNorm A 1 < 1+2/(n:ℝ) := lt_of_not_ge under
  refine ⟨R,Equiv.ext fun x => R.symm_apply_eq.mpr (inv x).symm,crossed,by linarith,
    W ∪ W.image I,?_,fun x hx => (off x hx).2⟩
  have count : #(W ∪ W.image I) ≤ #W + #W :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have le : (#(W ∪ W.image I):ℝ) ≤ #W + (#W : ℝ) := by exact_mod_cast count
  linarith

/-- A heavy row strictly loses at step one. The lower bound for A then persists
at every positive step, including arbitrarily late comparisons. -/
theorem near_comparisons :
    ∃ A : Equiv.Perm K, A.symm = A ∧ rate A = poweredNorm A 1 ∧
      1+2/(n:ℝ) ≤ H * poweredNorm A 1 ∧ H * poweredNorm A 1 ≤ 1+2/(n:ℝ)+8/H ∧
      (∀ k : ℕ, 0 < k → poweredNorm A 1 ^ k ≤ 2*worst A k) ∧
      ∀ Q : Equiv.Perm K, ∀ a b, a ≠ 0 → 4+12*H < ddt Q a b → worst A 1 < worst Q 1 := by
  obtain ⟨A,inv,lo,hi,S,size,off⟩ := near_involution hK hn
  have hN : 3 ≤ Fintype.card K := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^10) (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨A,inv,rate_of_involution A inv hN,lo,hi,fun _ hk => involution_tv_lower A inv hN hk,?_⟩
  intro Q a b ha heavy
  have h : 4+2*(#S : ℝ) < (ddt Q a b : ℝ) := by linarith
  exact one_step_comparison hK (by omega) A S off Q ha (b := b) (by exact_mod_cast h)

end KeyAlternating.Even
