import KeyAlternating.Compact.SharedGaps

/-!
# Accounting for switches on translation pairs

A switch is a transposition of `x` and `x+1`. Its two endpoints change
sign. If no two switched endpoints are inverse to one another, the two
orientations of their incident inversion edges account for all changes.
-/

open Finset

namespace KeyAlternating.CompactOdd

variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

/-- Each marked site supplies both endpoints of its switch. -/
def endpoints (B : Finset K) : Finset K := B ∪ B.image (fun x => x+1)

lemma mem_endpoints (B : Finset K) (z : K) :
    z ∈ endpoints B ↔ z ∈ B ∨ z+1 ∈ B := by
  rw [endpoints, mem_union, mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨x,hx,rfl⟩
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact fun h => ⟨z+1,h,by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩

lemma endpoints_translate (B : Finset K) (z : K) :
    z+1 ∈ endpoints B ↔ z ∈ endpoints B := by
  rw [mem_endpoints, mem_endpoints, add_assoc, CharTwo.add_self_eq_zero, add_zero, or_comm]

omit [CharP K 2] in
lemma card_endpoints (B : Finset K) (once : ∀ x ∈ B, x+1 ∉ B) : #(endpoints B) = 2*#B := by
  have dis : Disjoint B (B.image (fun x => x+1)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y,hyB,rfl⟩ := mem_image.mp hy
    exact once y hyB hx
  rw [endpoints, card_union_of_disjoint dis, card_image_of_injective _
    (show Function.Injective (fun x : K => x+1) from fun _ _ h => add_right_cancel h), two_mul]

private def exchangeSites (B : Finset K) (z : K) := if z ∈ endpoints B then z+1 else z

private lemma exchange_twice (B : Finset K) : Function.Involutive (exchangeSites B) := by
  intro z
  by_cases hz : z ∈ endpoints B
  · simp [exchangeSites, hz, endpoints_translate, add_assoc, CharTwo.add_self_eq_zero]
  simp [exchangeSites, hz]

/-- The involution implementing all the selected switches. -/
def switches (B : Finset K) : Equiv.Perm K := (exchange_twice B).toPerm

lemma switches_apply (B : Finset K) (z : K) :
    switches B z = if z ∈ endpoints B then z+1 else z := rfl

lemma switches_translate (B : Finset K) (z : K) :
    switches B (z+1) = switches B z + 1 := by
  simp only [switches_apply, endpoints_translate]
  split_ifs <;> rfl

lemma switches_twice (B : Finset K) (z : K) : switches B (switches B z) = z :=
  exchange_twice B z

variable [Fintype K]

lemma switches_support (B : Finset K) : #{z | switches B z ≠ z} = #(endpoints B) := by
  apply congrArg Finset.card
  ext x
  by_cases h : x ∈ endpoints B <;> simp [switches_apply,h]


/-- Each switched endpoint changes two summands by `-2β` each. -/
theorem switch_delta (X : K → ℝ) (flip : ∀ z, X (z+1) = -X z) (B : Finset K) (β : ℝ)
    (separate : ∀ z ∈ endpoints B, z⁻¹ ∉ endpoints B)
    (sign : ∀ z ∈ endpoints B, X z * X z⁻¹ = β) :
    (∑ z, X (switches B z) * X (switches B z⁻¹)) =
      (∑ z, X z * X z⁻¹) - 4*β*#(endpoints B) := by
  let d := fun z => if z ∈ endpoints B then 2*β else 0
  have point (z : K) : X (switches B z) * X (switches B z⁻¹) =
      X z * X z⁻¹ - d z - d z⁻¹ := by
    by_cases hz : z ∈ endpoints B
    · simp only [switches_apply, d, hz, separate z hz, ite_true, ite_false, flip]
      rw [neg_mul, sign z hz]
      ring
    by_cases hi : z⁻¹ ∈ endpoints B
    · have h := sign z⁻¹ hi
      rw [inv_inv, mul_comm] at h
      simp only [switches_apply, d, hz, hi, ite_true, ite_false, flip, mul_neg, h]
      ring
    simp [switches_apply, d, hz, hi]
  have hi : (∑ z, d z⁻¹) = ∑ z, d z := Equiv.sum_comp (Equiv.inv K) d
  have hd : (∑ z, d z) = #(endpoints B) * (2*β) := by simp [d]
  simp only [point, sum_sub_distrib, hi, hd]
  ring

end KeyAlternating.CompactOdd
