import KeyAlternating.Compact.OddCutoff

/-!
# The eight signed requests

For equal word signs we control the forward edge, and for unequal signs
the reverse edge. The counts for the two possible free signs are the
rounded half-sum and half-difference of the desired corrections.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

noncomputable section

def cellGoal (s : ℝ) (i j : Bool) := if i = false ∧ j = false then s else 0

def edgeGoal (s : ℝ) (i : Bool) := if i = false then s else 0

structure Errors where
  cell : Bool → Bool → ℝ
  out : Bool → ℝ
  back : Bool → ℝ

namespace Errors

variable (d : Errors)

def balance (i j : Bool) :=
  if i = j then d.out i + d.cell i (!i) else d.back j + d.cell j j

def request (w : Slot) : ℤ :=
  round ((d.cell w.1 w.2.1 + pm w.2.2 * d.balance w.1 w.2.1) / 2)

def plus (i j : Bool) : ℝ := d.request (i,j,false)
def minus (i j : Bool) : ℝ := d.request (i,j,true)

lemma rounded (i j : Bool) :
    |d.cell i j - (d.plus i j + d.minus i j)| ≤ 1 ∧
    |d.balance i j - (d.plus i j - d.minus i j)| ≤ 1 := by
  have p := abs_le.mp (abs_sub_round ((d.cell i j + d.balance i j)/2))
  have m := abs_le.mp (abs_sub_round ((d.cell i j - d.balance i j)/2))
  have hp : d.plus i j = (round ((d.cell i j + d.balance i j)/2) : ℝ) := by
    simp [plus,request,pm]
  have hm : d.minus i j = (round ((d.cell i j - d.balance i j)/2) : ℝ) := by
    simp [minus,request,pm,sub_eq_add_neg]
  rw [hp,hm]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma size {s : ℝ} (hs : 1 ≤ s)
    (hc : ∀ i j, |d.cell i j| ≤ 100001*s)
    (hp : ∀ i, |d.out i| ≤ 100001*s) (hq : ∀ j, |d.back j| ≤ 100001*s)
    (w : Slot) : |(d.request w : ℝ)| ≤ 200003*s := by
  obtain ⟨i,j,u⟩ := w
  have hb : |d.balance i j| ≤ 200002*s := by
    unfold balance
    split
    · exact (abs_add_le _ _).trans (by linarith [hp i,hc i (!i)])
    · exact (abs_add_le _ _).trans (by linarith [hq j,hc j j])
  let y := (d.cell i j + pm u * d.balance i j) / 2
  have hy : |y| ≤ 200002*s := by
    unfold y
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := abs_add_le (d.cell i j) (pm u * d.balance i j)
    rw [abs_mul,pm_abs,one_mul] at h
    linarith [hc i j]
  change |(round y : ℝ)| ≤ _
  have h := abs_sub_round y
  rw [abs_le] at h hy ⊢
  constructor <;> linarith

def debitD (i j : Bool) (w : Slot) : ℝ :=
  if w.1 = i ∧ w.2.1 = j then 1 else 0

def debitP (i : Bool) (w : Slot) : ℝ := if w.1 = i then pm (fwd w) else 0

def debitQ (j : Bool) (w : Slot) : ℝ := if w.2.1 = j then pm (rev w) else 0

def cost (f : Slot → ℝ) := ∑ w, (d.request w : ℝ) * f w

lemma cell_error (i j : Bool) : |d.cell i j - d.cost (debitD i j)| ≤ 1 := by
  have eq : d.cost (debitD i j) = d.plus i j + d.minus i j := by
    cases i <;> cases j <;>
      simp [cost,Slot,Fintype.sum_prod_type,debitD,plus,minus,add_comm]
  rw [eq]
  exact (d.rounded i j).1

lemma out_error (i : Bool) : |d.out i - d.cost (debitP i)| ≤ 2 := by
  have eq : d.cost (debitP i) =
      d.plus i i - d.minus i i - (d.plus i (!i) + d.minus i (!i)) := by
    cases i <;>
      simp [cost,Slot,Fintype.sum_prod_type,debitP,fwd,plus,minus,pm] <;> ring
  rw [eq]
  have hn := abs_le.mp (d.rounded i (!i)).1
  have hd := abs_le.mp (d.rounded i i).2
  simp only [balance,ite_true] at hd
  rw [abs_le]
  constructor <;> linarith

lemma back_error (j : Bool) : |d.back j - d.cost (debitQ j)| ≤ 2 := by
  have eq : d.cost (debitQ j) =
      d.plus (!j) j - d.minus (!j) j - (d.plus j j + d.minus j j) := by
    cases j <;>
      simp [cost,Slot,Fintype.sum_prod_type,debitQ,rev,plus,minus,pm] <;> ring
  rw [eq]
  have hd := abs_le.mp (d.rounded j j).1
  have hn := abs_le.mp (d.rounded (!j) j).2
  have ne : (!j) ≠ j := by cases j <;> decide
  simp only [balance,ite_eq_right ne] at hn
  rw [abs_le]
  constructor <;> linarith

end Errors
end
end KeyAlternating.CompactOdd
