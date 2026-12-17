import KeyAlternating.Compact.OddRequests
import KeyAlternating.Compact.OddSums

/-!
# Independent single-site corrections

Both neighbor maps reverse the same sign. No edge has two changed endpoints,
so each chosen site contributes exactly twice to the ordered edge sum.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
    {X T : K → ℝ} {rank : K ≃ Fin (Fintype.card K)} {c : Cuts K}

omit [CharP K 2] [DecidableEq K] in
lemma batch_label {w : Slot} {z : K} (hz : z ∈ batch rank X T c w) :
    color X z = 1 ∧ X z⁻¹ * X (z+1)⁻¹ = pm w.1 ∧
    X z * X (z+1)⁻¹ = pm w.2.1 ∧ (T (z+1) = -1 ∨ T (partner K z) = -1) := by
  obtain ⟨a,b,d,_,p,q⟩ := mem_batch rank X T hz
  rw [color,a,b,d,p,q]
  obtain ⟨i,j,u⟩ := w
  cases i <;> cases j <;> norm_num [fwd,rev,pm]

omit [CharP K 2] in
lemma site_color {z : K} (hz : z ∈ sites rank X T c) : color X z = 1 := by
  obtain ⟨w,_,h⟩ := mem_biUnion.mp hz
  exact (batch_label h).1

omit [Fintype K] [DecidableEq K] in
lemma partner_twice (z : K) : partner K (partner K z) = z := by
  rw [partner_apply,partner_apply,inv_inv,add_assoc,CharTwo.add_self_eq_zero,add_zero,inv_inv]

/-- A site with the same two partners cannot meet the negative-neighbor test. -/
lemma shared_untouched (shift : ∀ z, X (z+1) = -X z) (share : ∀ z, z+1 = partner K z → T z = X z)
    {z : K} (h : z+1 = partner K z) : z ∉ sites rank X T c := by
  intro hz
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hz
  have lab := batch_label hw
  have hn : T (z+1) = -1 := by
    rcases lab.2.2.2 with t|t
    · exact t
    · rw [h,t]
  have hm : (z+1)+1 = partner K (z+1) := by
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,h,partner_twice]
  rw [share _ hm,shift] at hn
  have eq : (z+1)⁻¹ = z⁻¹+1 := by rw [h,partner_apply,inv_inv]
  have a := lab.1
  obtain ⟨_,hb,_⟩ := mem_batch rank X T hw
  rw [color,eq,shift,hb] at a
  obtain ⟨i,j,u⟩ := w
  cases j <;> norm_num [pm] at a <;> linarith

lemma back_label (shift : ∀ z, X (z+1) = -X z) (share : ∀ z, z+1 = partner K z → T z = X z)
    {w : Slot} {z : K} (hz : z ∈ batch rank X T c w) :
    -(X z * X (partner K z)) = pm w.2.1 := by
  have ne (e : z+1 = partner K z) : False :=
    shared_untouched shift share e (mem_biUnion.mpr ⟨_,mem_univ _,hz⟩)
  have h₀ : z ≠ 0 := by intro h; apply ne; simp [partner_apply,h]
  have h₁ : z ≠ 1 := by intro h; apply ne; simp [partner_apply,h,CharTwo.add_self_eq_zero]
  rw [partner_eq h₀ h₁,shift,mul_neg,neg_neg]
  exact (batch_label hz).2.2.1

omit [CharP K 2] in
lemma corrected_sign (ht : Sign T) : Sign (corrected rank X T c) := by
  intro z
  unfold corrected
  split <;> simp [ht z]

omit [CharP K 2] in
lemma adjusted_edges (p : Equiv.Perm K) (inv : ∀ z, p (p z) = z)
    (step : ∀ z, color X (p z) = -color X z) (w : K → Prop) [DecidablePred w]
    (hw : ∀ z, w (p z) ↔ w z) :
    let V := corrected rank X T c
    (∑ z, if w z then V z * V (p z) else 0) =
      (∑ z, if w z then T z * T (p z) else 0) -
      4 * ∑ z ∈ sites rank X T c, if w z then T z * T (p z) else 0 := by
  let S := sites rank X T c
  let f := fun z => if w z then T z * T (p z) else 0
  let g := fun z => if z ∈ S then f z else 0
  have sym (z) : f (p z) = f z := by simp only [f,inv,hw,mul_comm (T (p z))]
  have hg : ∑ z, g z = ∑ z ∈ S, f z := by simp [g]
  have point (z) : (if w z then corrected rank X T c z * corrected rank X T c (p z) else 0) =
      f z - 2*g z - 2*g (p z) := by
    have apart (a : z ∈ S) (b : p z ∈ S) : False := by
      have e := step z
      rw [site_color a,site_color b] at e
      norm_num at e
    simp only [g,sym]
    by_cases a : z ∈ S
    · have b : p z ∉ S := apart a
      simp only [corrected,show sites rank X T c = S from rfl,a,b,↓reduceIte,f]
      split <;> ring
    by_cases b : p z ∈ S <;>
      simp only [corrected,show sites rank X T c = S from rfl,a,b,↓reduceIte,f] <;>
      split <;> ring
  dsimp only
  simp_rw [point]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,Equiv.sum_comp p g,hg]
  change (∑ z, f z) - 2 * ∑ z ∈ S, f z - 2 * ∑ z ∈ S, f z =
    (∑ z, f z) - 4 * ∑ z ∈ S, f z
  ring

end KeyAlternating.CompactOdd
