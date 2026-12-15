import KeyAlternating.TagGap

/-!
# Adjusting several sign sums

Each step reduces one error and keeps the others within their current bounds or the final tolerance.
The number of available sites allows the same budget for every coordinate.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

noncomputable def direction (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

lemma dir_abs (x : ℝ) : |direction x| = 1 := by unfold direction; split_ifs <;> norm_num

lemma move (x d : ℝ) (lo : 1 ≤ d) (hi : d ≤ 8) :
    |x-d*direction x| ≤ max 8 (|x|-1) := by
  have l : 8 ≤ max 8 (|x|-1) := le_max_left _ _
  have u : |x|-1 ≤ max 8 (|x|-1) := le_max_right _ _
  rw [abs_le]
  unfold direction
  split_ifs <;> constructor <;> linarith [le_abs_self x,neg_le_abs x]

variable {J : Type} [Fintype J] [DecidableEq J] (P : Tag K → Prop)
    (f : Tag K → J → ℝ)

/-- A step can reduce any one coordinate without losing the previous bounds. -/
def CanTune (A : Tag K) : Prop :=
  ∀ i : J, ∃ B, A.Near B 2 ∧ P B ∧
    |f B i| ≤ max 8 (|f A i|-1) ∧ ∀ j, |f B j| ≤ max 8 |f A j|

lemma tune_one (i : J) (hp : P A) (step : ∀ B, A.Near B (2*m) → P B → CanTune P f B) :
    ∃ B, A.Near B (2*m) ∧ P B ∧ |f B i| ≤ max 8 (|f A i|-m) ∧
      ∀ j, |f B j| ≤ max 8 |f A j| := by
  induction m generalizing A with
  | zero =>
    exact ⟨A,Near.refl _ _,hp,by simp,fun _ => le_max_right _ _⟩
  | succ m ih =>
    obtain ⟨B,hB,pB,hi,all⟩ := step _ (Near.refl _ _) hp i
    obtain ⟨D,hD,pD,h,all'⟩ := ih pB fun C hC => step C ((hB.trans hC).mono (by omega))
    refine ⟨D,(hB.trans hD).mono (by omega),pD,h.trans (max_le (le_max_left _ _) ?_),fun j =>
      (all' j).trans (max_le (le_max_left _ _) (all j))⟩
    push_cast
    rcases le_max_iff.mp hi with ht|ht
    · exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m] : |f B i|-m ≤ 8) (le_max_left _ _)
    · exact le_trans (by linarith : |f B i|-m ≤ |f A i|-((m:ℝ)+1)) (le_max_right _ _)

lemma tune_set (S : Finset J) (hp : P A)
    (start : ∀ j, |f A j| ≤ 8+m)
    (step : ∀ B, A.Near B (2*m*#S) → P B → CanTune P f B) :
    ∃ B, A.Near B (2*m*#S) ∧ P B ∧ ∀ j, |f B j| ≤ if j ∈ S then (8:ℝ) else 8+m := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨A,Near.refl _ _,hp,by simpa using start⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_succ] at step ⊢
    obtain ⟨B,hB,pB,h⟩ := ih hp start fun B hB => step B (hB.mono (by omega))
    obtain ⟨D,hD,pD,gi,g⟩ := tune_one (m := m) P f i pB fun C hC => step C (hB.trans hC)
    refine ⟨D,hB.trans hD,pD,fun j => ?_⟩
    by_cases eq : j = i
    · subst j
      have z := h i
      simp only [hi,ite_false] at z
      rw [ite_eq_left (mem_insert_self _ _)]
      exact gi.trans (max_le le_rfl (by linarith))
    simp only [mem_insert,eq,false_or]
    exact (g j).trans (max_le (by split_ifs <;> simp) (h j))

def budget (s : ℝ) := 15000*s

/-- At most six coordinates need adjustment in any stage. -/
theorem tune (hj : Fintype.card J ≤ 6) (hp : P A) (hs : 1 ≤ s)
    (start : ∀ j, |f A j| ≤ 1201*s)
    (step : ∀ B m, A.Near B m → s+m ≤ budget s → P B → CanTune P f B) :
    ∃ B m, A.Near B m ∧ s+m ≤ budget s ∧ P B ∧ ∀ j, |f B j| ≤ 8 := by
  let n := ⌈1201*s⌉₊
  have low : 1201*s ≤ (n:ℝ) := Nat.le_ceil _
  have high : (n:ℝ) < 1201*s+1 := Nat.ceil_lt_add_one (by positivity)
  have size : s+((2*n*#(univ : Finset J):ℕ):ℝ) ≤ budget s := by
    rw [card_univ]
    push_cast
    have h : (Fintype.card J:ℝ) ≤ 6 := by exact_mod_cast hj
    unfold budget
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨B,ne,p,z⟩ := tune_set (m := n) P f univ hp (fun j => by linarith [start j])
    (fun B h => step B _ h size)
  exact ⟨B,_,ne,size,p,by simpa using z⟩

end Tag
end KeyAlternating.Fast
