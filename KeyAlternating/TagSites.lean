import KeyAlternating.PatternSums

/-!
# Sites for the sign adjustments

Changing two sites affects at most four pattern counts at their starting positions.
Inverting the permutation moves the changed sites to their images.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

structure Tag (K : Type*) where
  F : Equiv.Perm K
  τ : K → ℝ
  sign : Sign τ

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

/-- The inverse carries each sign to the image of its site. -/
def rev (A : Tag K) : Tag K := ⟨A.F.symm,A.τ ∘ A.F.symm,fun _ => A.sign _⟩

def Near (A B : Tag K) (m : ℕ) : Prop :=
  ∃ S : Finset K, #S ≤ m ∧ ∀ x, x ∉ S → B.F x = A.F x ∧ B.τ x = A.τ x

lemma Near.refl (A : Tag K) (m : ℕ) : A.Near A m := ⟨∅,by simp,by simp⟩

lemma Near.mono (h : A.Near B m) (le : m ≤ k) : A.Near B k := by
  obtain ⟨S,hS,same⟩ := h
  exact ⟨S,hS.trans le,same⟩

lemma Near.trans (h : A.Near B m) (g : B.Near D k) : A.Near D (m+k) := by
  obtain ⟨S,hS,same⟩ := h
  obtain ⟨U,hU,eq⟩ := g
  refine ⟨S ∪ U,(card_union_le _ _).trans (Nat.add_le_add hS hU),?_⟩
  intro x hx
  simp only [mem_union,not_or] at hx
  exact ⟨(eq x hx.2).1.trans (same x hx.1).1,(eq x hx.2).2.trans (same x hx.1).2⟩

lemma Near.rev (h : A.Near B m) : A.rev.Near B.rev m := by
  obtain ⟨S,hS,same⟩ := h
  refine ⟨S.map A.F.toEmbedding,by rwa [card_map],?_⟩
  intro x hx
  have hn : A.F.symm x ∉ S := fun t => hx (mem_map.mpr ⟨_,t,A.F.apply_symm_apply _⟩)
  have eq := (same _ hn).1.trans (A.F.apply_symm_apply x)
  have inv := B.F.symm_apply_eq.mpr eq.symm
  simp only [Tag.rev,Function.comp_apply,inv,(same _ hn).2,and_self]

lemma Near.flat (h : A.Near B m) (f : Flat e X (X ∘ A.F) A.τ s) :
    Flat e X (X ∘ B.F) B.τ (s+m) := by
  obtain ⟨S,hS,same⟩ := h
  let T := S ∪ S.map (Equiv.addRight e).toEmbedding
  have hT : #T ≤ m+m := (card_union_le _ _).trans (by rw [card_map]; omega)
  intro i j k u v
  let P := fun D : Tag K => patternSet e X (X ∘ D.F) D.τ i j k u v
  have eq (x : K) (hx : x ∉ T) : x ∈ P A ↔ x ∈ P B := by
    have h₁ := same x (fun ht => hx (mem_union_left _ ht))
    have h₂ := same (x+e) (fun ht => hx (mem_union_right _ (mem_map.mpr
      ⟨_,ht,show x+e+e=x by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]⟩)))
    simp only [P,mem_pattern,Function.comp_apply,h₁.1,h₁.2,h₂.1,h₂.2]
  have le₁ : #(P A) ≤ #(P B)+#T := by
    apply le_trans _ (card_union_le _ _)
    exact card_le_card fun x hx => mem_union.mpr (or_iff_not_imp_right.mpr fun h => (eq x h).mp hx)
  have le₂ : #(P B) ≤ #(P A)+#T := by
    apply le_trans _ (card_union_le _ _)
    exact card_le_card fun x hx => mem_union.mpr (or_iff_not_imp_right.mpr fun h => (eq x h).mpr hx)
  have a : (#(P A):ℝ) ≤ #(P B)+(m:ℝ)+m := by exact_mod_cast (by omega : #(P A) ≤ #(P B)+m+m)
  have b : (#(P B):ℝ) ≤ #(P A)+(m:ℝ)+m := by exact_mod_cast (by omega : #(P B) ≤ #(P A)+m+m)
  have h₀ : |32*(#(P A):ℝ)-r| ≤ 1200*s := f i j k u v
  change |32*(#(P B):ℝ)-r| ≤ _
  rw [abs_le]
  constructor <;> linarith only [a,b,abs_le.mp h₀, Nat.cast_nonneg (α := ℝ) m]

/-- Each prescribed pattern occurs outside any set of at most eight forbidden sites. -/
lemma pick (f : Flat e X (X ∘ A.F) A.τ s) (big : 1200*s+256 < r)
    {a b c u v : ℝ} (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1)
    (hu : |u| = 1) (hv : |v| = 1) (T : Finset K) (hT : #T ≤ 8) :
    ∃ x, x ∉ T ∧ X x = a ∧ X (A.F x) = b ∧ X (A.F (x+e)) = c ∧
      A.τ x = u ∧ A.τ (x+e) = v := by
  obtain ⟨i,rfl⟩ := pm_cases ha
  obtain ⟨j,rfl⟩ := pm_cases hb
  obtain ⟨k,rfl⟩ := pm_cases hc
  obtain ⟨z,rfl⟩ := pm_cases hu
  obtain ⟨w,rfl⟩ := pm_cases hv
  let P := patternSet e X (X ∘ A.F) A.τ i j k z w
  have low : 8 < (#P:ℝ) := by
    unfold P
    linarith only [big,abs_le.mp (f i j k z w)]
  have hn : ¬P ⊆ T := fun h => low.not_ge (by exact_mod_cast (card_le_card h).trans hT)
  obtain ⟨x,hx,out⟩ := not_subset.mp hn
  obtain ⟨⟨a,b,c⟩,u,v⟩ := (mem_pattern _ _ _ _ _ _).mp hx
  exact ⟨x,out,a,b,c,u,v⟩

end Tag
end KeyAlternating.Fast
