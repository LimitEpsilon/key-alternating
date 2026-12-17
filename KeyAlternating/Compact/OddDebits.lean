import KeyAlternating.Compact.OddPairs

/-!
# Total changes to each group

All the information about an edit that affects the sums is contained in
its slot and its original sign. Summing over its prefix gives the signed count.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
    {X T : K → ℝ} {rank : K ≃ Fin (Fintype.card K)} {c : Cuts K} {d : Errors}

omit [CharP K 2] in
lemma Realizes.cells (h : Realizes rank X T c d.request) (i j : Bool) :
    cellSum X (corrected rank X T c) i j = cellSum X T i j - 2*d.cost (Errors.debitD i j) := by
  let f := fun z : K => if X z = pm i ∧ X z⁻¹ = pm j then T z else 0
  have sum : ∑ z ∈ sites rank X T c, f z = d.cost (Errors.debitD i j) := by
    refine h.sum f _ ?_
    intro w z hz
    obtain ⟨ha,hb,_⟩ := mem_batch rank X T hz
    simp [f,ha,hb,pm_eq,Errors.debitD,mul_ite]
  have ss : (∑ z ∈ sites rank X T c, f z) = ∑ z, if z ∈ sites rank X T c then f z else 0 := by
    exact (by simp [f, ite_and])
  rw [← sum,ss]
  unfold cellSum
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ sites rank X T c <;> simp [f,corrected,hz]
  split <;> ring

lemma Realizes.forward (h : Realizes rank X T c d.request) (shift : ∀ z, X (z+1) = -X z)
    (i : Bool) :
    outSum X (corrected rank X T c) i = outSum X T i - 4*d.cost (Errors.debitP i) := by
  let w := fun z : K => X z⁻¹ * X (z+1)⁻¹ = pm i
  let p := Equiv.addRight (1:K)
  have inv (z) : p (p z) = z := by
    change z+1+1 = z
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hw (z) : w (p z) ↔ w z := by
    change X (z+1)⁻¹ * X (z+1+1)⁻¹ = _ ↔ _
    rw [show z+1+1 = z from inv z,mul_comm]
  refine (adjusted_edges (rank := rank) (T := T) (c := c) p inv
    (color_forward X shift) w hw).trans ?_
  change outSum X T i - 4 * (∑ z ∈ sites rank X T c, if w z then T z * T (z+1) else 0) = _
  congr 2
  refine h.sum _ _ ?_
  intro k z hz
  have e : w z ↔ k.1 = i := by
    unfold w
    rw [(batch_label hz).2.1,pm_eq]
  simp [e,Errors.debitP,(mem_batch rank X T hz).2.2.2.2.1,mul_ite]

lemma Realizes.reverse (h : Realizes rank X T c d.request) (shift : ∀ z, X (z+1) = -X z)
    (share : ∀ z, z+1 = partner K z → T z = X z) (j : Bool) :
    inSum X (corrected rank X T c) j = inSum X T j - 4*d.cost (Errors.debitQ j) := by
  let w := fun z : K => -(X z * X (partner K z)) = pm j
  have hw (z) : w (partner K z) ↔ w z := by
    unfold w
    rw [partner_twice,mul_comm]
  refine (adjusted_edges (rank := rank) (T := T) (c := c) (partner K) partner_twice
    (color_reverse X shift) w hw).trans ?_
  change inSum X T j - 4 * (∑ z ∈ sites rank X T c, if w z then T z * T (partner K z) else 0) = _
  congr 2
  refine h.sum _ _ ?_
  intro k z hz
  have e : w z ↔ k.2.1 = j := by
    unfold w
    rw [back_label shift share hz,pm_eq]
  simp [e,Errors.debitQ,(mem_batch rank X T hz).2.2.2.2.2,mul_ite]

end KeyAlternating.CompactOdd
