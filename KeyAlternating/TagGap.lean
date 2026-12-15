import KeyAlternating.TagSites

/-!
# Removing pairs with a common gap

A swap can create the prescribed gap only at the two changed pairs.
For each first site, at most four choices of the second site need exclusion.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

lemma twice (x e : K) : x+e+e = x := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

lemma plus_eq {x y e : K} : x+e = y ↔ x = y+e :=
  ⟨fun h => by rw [← h,twice],fun h => by rw [h,twice]⟩

lemma gap_eq {x y e : K} : x+y = e ↔ x = y+e := by
  rw [← two_sub_eq_add,sub_eq_iff_eq_add,add_comm e]

def Gap (A : Tag K) (e : K) := ∀ x, A.F x + A.F (x+e) ≠ e

lemma Gap.rev (g : A.Gap e) : A.rev.Gap e := by
  intro x h
  change A.F.symm x + A.F.symm (x+e) = e at h
  rw [add_comm,gap_eq] at h
  apply g (A.F.symm x)
  rw [← h,A.F.apply_symm_apply,A.F.apply_symm_apply,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]

def swap (A : Tag K) (x y : K) : Tag K :=
  ⟨(Equiv.swap x y).trans A.F,A.τ,A.sign⟩

lemma swap_near (A : Tag K) (x y : K) : A.Near (A.swap x y) 2 := by
  refine ⟨{x,y},(card_insert_le _ _).trans (by simp),?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton,not_or] at hz
  simp [swap,Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]

def avoid (A : Tag K) (e x : K) : Finset K :=
  {x,x+e,A.F.symm (A.F (x+e)+e),A.F.symm (A.F x+e)+e}

lemma avoid_small (A : Tag K) (e x : K) : #(A.avoid e x) ≤ 8 := by
  unfold avoid
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_insert_le _ _).trans (by simp)

lemma swap_safe (he : e ≠ 0) {x y : K} (hy : y ∉ A.avoid e x) (z : K)
    (h : (A.swap x y).F z + (A.swap x y).F (z+e) = e) :
    z ≠ x ∧ A.F z + A.F (z+e) = e := by
  simp only [avoid,mem_insert,mem_singleton,not_or] at hy
  have ne (v : K) : v+e ≠ v := by simpa using he
  have first : (A.swap x y).F x + (A.swap x y).F (x+e) ≠ e := by
    simp only [swap,Equiv.trans_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (ne x) (Ne.symm hy.2.1)]
    rw [ne_eq,gap_eq]
    exact fun hx => hy.2.2.1 (A.F.eq_symm_apply.mpr hx)
  have second : (A.swap x y).F y + (A.swap x y).F (y+e) ≠ e := by
    have ne' : y+e ≠ x := mt plus_eq.mp hy.2.1
    simp only [swap,Equiv.trans_apply,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ne' (ne y)]
    rw [ne_eq,add_comm,gap_eq]
    exact fun hx => hy.2.2.2 (plus_eq.mp (A.F.eq_symm_apply.mpr hx))
  have h' : (A.swap x y).F (z+e) + (A.swap x y).F (z+e+e) = e := by
    rw [twice,add_comm,h]
  have hx : z ≠ x := by rintro rfl; contradiction
  have hy' : z ≠ y := by rintro rfl; contradiction
  have hx' : z+e ≠ x := by intro u; rw [u] at h'; contradiction
  have hy'' : z+e ≠ y := by intro u; rw [u] at h'; contradiction
  simp only [swap,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hx hy',
    Equiv.swap_apply_of_ne_of_ne hx' hy''] at h
  exact ⟨hx,h⟩

lemma Gap.swap (g : A.Gap e) (he : e ≠ 0) {x y : K} (hy : y ∉ A.avoid e x) :
    (A.swap x y).Gap e := fun z h => g z (swap_safe he hy z h).2

/-- At most one swap per offending site suffices. -/
theorem remove_gap (he : e ≠ 0) (f : Flat e X (X ∘ A.F) A.τ s)
    (bad : #{x | A.F x + A.F (x+e) = e} ≤ m)
    (big : 1200*(s+2*m)+256 < r) :
    ∃ B, A.Near B (2*m) ∧ B.Gap e := by
  induction m generalizing A s with
  | zero =>
    refine ⟨A,Near.refl _ _,fun x h => ?_⟩
    exact (Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩).not_ge bad
  | succ m ih =>
    by_cases g : A.Gap e
    · exact ⟨A,Near.refl _ _,g⟩
    unfold Gap at g
    push Not at g
    obtain ⟨x,hx⟩ := g
    push_cast at big
    have one : |(1:ℝ)| = 1 := abs_one
    obtain ⟨y,hy,_⟩ := pick f (by linarith [Nat.cast_nonneg (α := ℝ) m])
      one one one one one (A.avoid e x) (avoid_small _ _ _)
    have small : #{z | (A.swap x y).F z + (A.swap x y).F (z+e) = e} ≤ m := by
      have lt : #{z | (A.swap x y).F z + (A.swap x y).F (z+e) = e} <
          #{z | A.F z + A.F (z+e) = e} := by
        apply card_lt_card
        constructor
        · intro z hz
          exact mem_filter.mpr ⟨mem_univ _,(swap_safe he hy z (mem_filter.mp hz).2).2⟩
        · intro h
          exact (swap_safe he hy x (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hx⟩))).2).1 rfl
      omega
    have close := swap_near A x y
    obtain ⟨B,near,gap⟩ := ih (close.flat f) small (by push_cast; linarith)
    exact ⟨B,(close.trans near).mono (by omega),gap⟩

end Tag
end KeyAlternating.Fast
