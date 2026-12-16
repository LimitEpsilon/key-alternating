import KeyAlternating.Basic

/-!
# Fixing the transpositions that meet a set

For an involution, fixing every point of a set and its image gives another
involution. Adjoining one point to the set edits at most two sites. Thus a
property that first holds during this process has witnesses one edit apart.
-/

open Finset

namespace KeyAlternating

section Edits

variable {V : Type*} [DecidableEq V] (P : Equiv.Perm V) (hP : Function.Involutive P)

private def fixSites (W : Finset V) (x : V) := if x ∈ W ∨ P x ∈ W then x else P x

include hP in
private lemma fixSites_involutive (W : Finset V) : Function.Involutive (fixSites P W) := by
  intro x
  by_cases h : x ∈ W ∨ P x ∈ W
  · rw [show fixSites P W x = x from ite_eq_left h,show fixSites P W x = x from ite_eq_left h]
  · have h' : P x ∉ W ∧ x ∉ W := (not_or.mp h).symm
    rw [show fixSites P W x = P x from ite_eq_right h]
    simp [fixSites,h'.1,h'.2,hP x]

/-- Remove the transpositions that have an endpoint in W. -/
def fixTranspositions (W : Finset V) : Equiv.Perm V :=
  (fixSites_involutive P hP W).toPerm

include hP in
/-- There is a first edit at which B holds. No monotonicity of B is needed. -/
theorem fix_crossing (W : Finset V) (B : Equiv.Perm V → Prop) (start : ¬ B P)
    (finish : ∀ R : Equiv.Perm V, (∀ x ∈ W, R x = x) → B R) :
    ∃ A A' : Equiv.Perm V, Function.Involutive A ∧ Function.Involutive A' ∧ ¬ B A ∧ B A' ∧
      (∀ x, x ∉ W ∪ W.image P → A x = P x ∧ A' x = P x) ∧
      ∃ S : Finset V, #S ≤ 2 ∧ ∀ x, x ∉ S → A x = A' x := by
  classical
  let F := fixTranspositions P hP
  have at_site (T : Finset V) (x : V) :
      F T x = if x ∈ T ∨ P x ∈ T then x else P x := rfl
  have off (T : Finset V) (sub : T ⊆ W) (x : V) (hx : x ∉ W ∪ W.image P) :
      F T x = P x := by
    rw [at_site,ite_eq_right]
    rintro (h|h)
    · exact hx (mem_union_left _ (sub h))
    · exact hx (mem_union_right _ (mem_image.mpr ⟨P x,sub h,hP x⟩))
  have change : ∃ T : Finset V, ∃ y, insert y T ⊆ W ∧ ¬ B (F T) ∧ B (F (insert y T)) := by
    have last : B (F W) := finish _ fun x hx => by simp [at_site,hx]
    clear finish off
    induction W using Finset.induction_on with
    | empty =>
      have eq : F ∅ = P := by ext x; simp [at_site]
      exact (start (eq ▸ last)).elim
    | @insert x U _ ih =>
      by_cases h : B (F U)
      · obtain ⟨T,y,sub,lo,hi⟩ := ih h
        exact ⟨T,y,sub.trans (subset_insert _ _),lo,hi⟩
      · exact ⟨U,x,Subset.rfl,h,last⟩
  obtain ⟨T,y,sub,lo,hi⟩ := change
  refine ⟨F T,F (insert y T),fixSites_involutive P hP _,fixSites_involutive P hP _,lo,hi,
    fun x hx => ⟨off T ((subset_insert _ _).trans sub) x hx,off _ sub x hx⟩,
    {y,P y},card_le_two,?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton,not_or] at hx
  have ne : P x ≠ y := fun h => hx.2 ((hP x).symm.trans (congrArg P h))
  simp [at_site,hx.1,ne]

end Edits

/-- Fixing a set closed under translation by a forces a large diagonal
entry. In particular this applies to every a in a fixed additive subspace. -/
lemma ddt_fixed {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P : Equiv.Perm V) (W : Finset V) (fixed : ∀ x ∈ W, P x = x)
    {a : V} (closed : ∀ x ∈ W, x + a ∈ W) : #W ≤ ddt P a a := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,by rw [fixed _ (closed x hx),fixed _ hx,add_sub_cancel_left]⟩

end KeyAlternating
