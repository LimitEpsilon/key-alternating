import KeyAlternating.PatternMoment

/-!
# Multiplicities for the two directions of a tag pair

The difference of two reciprocals has at most four preimages.
Away from the poles, the sum of their cubes is a cubic in their sum.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

variable {a e : K} (ha : a ≠ 0) (he : e ≠ 0)

include he hK hn ha in
lemma scaled_count (t : K) :
    #{x | scaledInv ha x + scaledInv ha (x+e) = t} ≤ 4 := by
  have eq (x : K) : scaledInv ha x + scaledInv ha (x+e) = t ↔
      Even.invPerm K (x+e) - Even.invPerm K x = t/a := by
    rw [eq_div_iff ha, mul_comm _ a, two_sub_eq_add, mul_add, add_comm]
    rfl
  simp only [eq]
  by_cases h : t/a = 0
  · have no (x : K) : Even.invPerm K (x+e) - Even.invPerm K x ≠ 0 :=
      sub_ne_zero.mpr ((Even.invPerm K).injective.ne (by simpa using he))
    simp [h,no]
  change ddt (Even.invPerm K) e (t/a) ≤ 4
  rw [Even.ddt_inv hK hn he h]
  split_ifs <;> decide

lemma few_inj (F : Equiv.Perm K) : Few F := by
  intro t
  refine le_trans (card_le_card (t := {F.symm t}) ?_) (by simp)
  intro x hx
  exact mem_singleton.mpr (F.eq_symm_apply.mpr (mem_filter.mp hx).2)

open Polynomial in
lemma cubic_fibers (b t : K) : #{x | x^3+b*x^2 = t} ≤ 3 := by
  let f : K[X] := X^3 + C b * X^2 - C t
  have hf : f ≠ 0 := by
    intro h
    have hx := congrArg (fun p : K[X] => p.coeff 3) h
    simp [f, coeff_X_pow] at hx
  refine le_trans ?_ ((Multiset.toFinset_card_le f.roots).trans
    ((card_roots' f).trans (show f.natDegree ≤ 3 by unfold f; compute_degree!)))
  apply card_le_card
  intro x hx
  rw [Multiset.mem_toFinset,mem_roots hf, IsRoot]
  simp [f,(mem_filter.mp hx).2]

lemma few_cubes (F : Equiv.Perm K) : Few (fun x => (F x)^3) := by
  intro t
  have h : #{x : K | x^3 = t} ≤ 3 := by simpa using cubic_fibers 0 t
  refine le_trans ?_ (h.trans (by decide : 3 ≤ 16))
  exact card_le_card_of_injOn F (by simp [Set.MapsTo]) F.injective.injOn

include he in
lemma few_forward : Few (fun x => x^3+(x+e)^3) := by
  intro t
  open Polynomial in
    let f : K[X] := C e * X^2 + C (e^2) * X + C (e^3-t)
    have hf : f ≠ 0 := by
      intro h
      have hx := congrArg (fun p : K[X] => p.coeff 2) h
      simp [f, -map_pow, -map_sub, he] at hx
    refine le_trans ?_ ((Multiset.toFinset_card_le f.roots).trans
      ((card_roots' f).trans (show f.natDegree ≤ 16 by unfold f; compute_degree!)))
    apply card_le_card
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hf, IsRoot]
    simp only [f,eval_add,eval_mul,eval_pow,eval_X,eval_C, ← (mem_filter.mp hx).2]
    linear_combination -(x^3+e*x^2+e^2*x) * (CharTwo.two_eq_zero (R := K))

include he ha in
lemma cube_pair (x : K) (hx : x ≠ 0) (hxe : x ≠ e) :
    let u := scaledInv ha x
    let v := scaledInv ha (x+e)
    u^3+v^3 = (u+v)^3 + (a/e)*(u+v)^2 := by
  intro u v
  have he' : x+e ≠ 0 := by rwa [← two_sub_eq_add, sub_ne_zero]
  have eq : u*v = a/e * (u+v) := by
    change a*x⁻¹*(a*(x+e)⁻¹) = a/e * (a*x⁻¹ + a*(x+e)⁻¹)
    field_simp
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [pow_succ (u+v) 2, show (u+v)^2 = u^2+v^2 by rw [add_sq,CharTwo.two_eq_zero (R := K)]; ring]
  have h : a/e * (u^2+v^2) = u*v*(u+v) := by
    rw [eq, mul_assoc,← sq, add_sq,CharTwo.two_eq_zero (R := K)]
    ring
  rw [h]
  linear_combination -(u*v*(u+v)) * (CharTwo.two_eq_zero (R := K))

include hn he ha hK in
lemma few_backward : Few (fun x => (scaledInv ha x)^3+(scaledInv ha (x+e))^3) := by
  intro t
  let f := fun x => scaledInv ha x + scaledInv ha (x+e)
  let T := univ.filter fun z : K => z^3+(a/e)*z^2 = t
  let S := fun z => univ.filter fun x => f x = z
  have bound : #(T.biUnion S) ≤ 3*4 := by
    apply card_biUnion_le.trans
    have h : ∑ z ∈ T, #(S z) ≤ ∑ _z ∈ T, 4 := sum_le_sum fun z _ =>
      scaled_count hK hn ha he z
    rw [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (cubic_fibers _ _))
  refine le_trans (card_le_card (t := insert 0 (insert e (T.biUnion S))) ?_) ?_
  · intro x hx
    simp only [mem_insert]
    by_cases h₁ : x = 0
    · exact Or.inl h₁
    by_cases h₂ : x = e
    · exact Or.inr (Or.inl h₂)
    refine Or.inr (Or.inr (mem_biUnion.mpr ⟨f x,mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
    exact (cube_pair ha he x h₁ h₂).symm.trans (mem_filter.mp hx).2
  · have h₁ := card_insert_le 0 (insert e (T.biUnion S))
    have h₂ := card_insert_le e (T.biUnion S)
    omega

end KeyAlternating.Fast
