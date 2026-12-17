import KeyAlternating.TagCharacters

/-!
# Testing the difference update on characters

A zero data mask tests the tag mean. Every other mask tests only the two exceptional differences.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

local notation "𝔽" => ZMod 2
variable {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual 𝔽 I)

/-- Summing over the last coordinate forces the two bit masks to agree. -/
lemma bit_sum (u b : I) :
    ∑ w, (chi (d u w + d b w) : ℝ) = if u = b then (Fintype.card I : ℝ) else 0 := by
  have h := sum_chi (d (u+b))
  simp only [show d (u+b) = 0 ↔ u = b by rw [map_eq_zero_iff _ d.injective, ← two_sub_eq_add,
    sub_eq_zero]] at h
  rw [map_add] at h
  exact_mod_cast h

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module 𝔽 K]
  {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
  (F : Equiv.Perm K) (g : K → I) (A : K ≃+ K) {a : K} (ha : a ≠ 0) (c : K)
  (S : (K × K × I) ≃+ (K × K × I))

local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)
local notation "D" => pairDual (traceDual hK hn) (pairDual (traceDual hK hn) d)
local notation "P" => repeated F g A ha c (transposeMap D S)

lemma pair_symmetric (hd : ∀ i x, d i x = d x i) (i x : K × K × I) :
    D i x = D x i := by
  simp only [pairDual_apply]
  rw [traceDual_symm hK hn i.1, traceDual_symm hK hn i.2.1, hd i.2.2]

/-- The part of the cross term that depends on the data mask and the channel. -/
noncomputable def tagPhase (a z : K) (b : I) : ℝ :=
  (chi (d b (g 0 + g a)) : ℝ) * Even.psi hK (z*c)

local notation "ψ" => Even.psi hK
local notation "L" => transposeMap D S

private lemma probe (w i : K) (t : I) (α z : K) (b : I) :
    (chi (D (α,z,b) (w,i,t)) : ℝ) =
      (ψ (α*w) : ℝ) * ψ (i*z) * chi (d b t) := by
  simp only [pairDual_apply,traceDual_apply,chi_add,Int.cast_mul,Even.psi,mul_comm i z,mul_assoc]

include hn in
private lemma total_sign (w : K) :
    ∑ j, (ψ (w*j) : ℝ) = if w = 0 then r else 0 := by
  rw [← Int.cast_sum,Even.sum_psi_mul hK hn]
  split <;> simp

private lemma probe_row (w i : K) (t : I) (b : I) (x : K) :
    row (fun u j v => (chi (D (u,j,v) (w,i,t)) : ℝ)) x b =
      (ψ (x*w) : ℝ) * (if i = 0 then r else 0) * chi (d b t) := by
  simp only [row,probe,← sum_mul,← mul_sum,total_sign hK hn]

private lemma probe_signed (w i : K) (t : I) (b : I) (x a : K) :
    signedRow (fun u j v => (chi (D (u,j,v) (w,i,t)) : ℝ)) (fun j => ψ (a*j)) x b =
      (ψ (x*w) : ℝ) * (if i = a then r else 0) * chi (d b t) := by
  have pt (j : K) : (ψ (a*j) : ℝ) * chi (D (x,j,b) (w,i,t)) =
      (ψ (x*w) : ℝ) * ψ ((i+a)*j) * chi (d b t) := by
    rw [probe,add_mul,Even.psi_add,Int.cast_mul]
    ring
  simp only [signedRow,pt,← sum_mul,← mul_sum,total_sign hK hn,Even.add_eq_zero_iff_eq']

variable (hd : ∀ i x, d i x = d x i)

include hd in
private lemma test_value (α z : K) (b : I) (j y : K) (v : I) :
    (chi (D (S.symm (α,z,b)) (L (j,y,v))) : ℝ) =
      (ψ (z*y) : ℝ) * Difference.sign hK d b α j v := by
  rw [transpose_apply D (pair_symmetric d hK hn hd), S.apply_symm_apply,probe]
  unfold Difference.sign
  rw [mul_comm y z]
  ring

include hd in
private lemma test_mean (α z : K) (b : I) :
    Difference.mean L (fun y => (chi (D (S.symm (α,z,b)) y) : ℝ)) =
      if z = 0 then Difference.sign hK d b α else fun _ _ => 0 := by
  have hr : r ≠ 0 := by positivity
  funext j v
  simp only [Difference.mean,test_value d hK hn S hd,← sum_mul,total_sign hK hn]
  split <;> simp [hr]

private lemma test_tag (w i : K) (t : I) (α : K) (b : I) :
    Difference.tag F g (Difference.sign hK d b α) i t =
      ∑ j, tagKernel d hK F g b α j * (chi (D (0,j,b) (w,i,t)) : ℝ) := by
  have h0 : ψ 0 = 1 := by simp [Even.psi,chi]
  simp only [probe,zero_mul,h0,Int.cast_one,one_mul,← mul_assoc,← sum_mul,
    tag_row_signed d hK hn,Difference.row,forward]
  ring

include hn in
private lemma erase_sign (w : K) :
    ∑ u ∈ univ.erase 0, (ψ (u*w) : ℝ) = (if w = 0 then r else 0) - 1 := by
  have h0 : ψ 0 = 1 := by simp [Even.psi,chi]
  rw [sum_erase_eq_sub (mem_univ _)]
  simp only [mul_comm _ w,total_sign hK hn,mul_zero,h0,Int.cast_one]

include hd in
/-- A character tests either the tag mean or the two exceptional tag differences. -/
theorem test_step (B : K ≃+ K)
    (adj : ∀ z w, ψ (z * A w) = ψ (B z * w))
    (x : K × K × I) (α z : K) (b : I) :
    r * ∑ y, kernel P x y * (chi (D (S.symm (α,z,b)) y) : ℝ) =
      maskStep B (fun j => ψ (a*j)) (tagPhase d hK g c a) (tagKernel d hK F g)
        (fun u => ψ (u*(F 0 + F a))) (fun u j v => chi (D (u,j,v) x)) α z b := by
  obtain ⟨w,i,t⟩ := x
  have hr : r ≠ 0 := by positivity
  have h0 : ψ 0 = 1 := by simp [Even.psi,chi]
  rw [Difference.step F g A c L _ ha]
  simp only [Difference.State.read,Difference.update,test_value d hK hn S hd,
    test_mean d hK hn S hd,maskStep]
  by_cases hz : z = 0
  · subst z
    simp only [ite_true,zero_mul,h0,Int.cast_one,one_mul,sub_self,mul_zero,ite_self,
      add_zero,← test_tag d hK hn F g w i t]
    by_cases hi : i = 0
    · subst i
      simp only [ite_true,Difference.tag_zero]
      split <;> ring
    · simp [hi]
  have tag0 (j : K) : Difference.tag F g (fun _ _ => 0) j t = 0 := by simp [Difference.tag]
  simp only [hz,ite_false,tag0,mul_zero,zero_sub,sub_zero,mul_zero,h0,Int.cast_one,
    one_mul,probe_row,probe_signed,← sum_mul,erase_sign hK hn]
  simp only [Difference.sign,mul_add z,adj,Even.psi_add,tagPhase,two_sub_eq_add,map_add,chi_add,Int.cast_mul]
  by_cases hi : i = 0
  · subst i
    simp only [Ne.symm ha,ite_true,ite_false]
    by_cases hw : w = 0
    · simp [hw,h0]; field_simp; ring
    · simp only [hw,ite_false,mul_zero,h0,Int.cast_one]; field_simp; ring
  · simp only [hi,ite_false]
    split <;> field_simp <;> ring

end KeyAlternating.Fast
