import KeyAlternating.Basic
import Mathlib.Data.BitVec

/-!
# A fast check of condition (★)

This file gives a decision procedure for condition (★) that computes the difference table only
once. The group is `XBits n`, the bit vectors of length `n` with XOR as addition. For
`N = 2 ^ n`, the procedure takes about `N ^ 3` steps.

## Main definitions

* `XBits`: the bit vectors of length `n`, with XOR as addition.
* `ddtArr`: the difference table of a permutation, as an array of arrays.
* `StarTab`: condition (★) for a table.

## Main results

* `star_iff_starTab`: a permutation satisfies condition (★) exactly when its table does.
-/

open Finset

namespace KeyAlternating

/-- The bit vectors of length `n`, with XOR as addition. -/
def XBits (n : ℕ) := BitVec n

namespace XBits

variable {n : ℕ}

instance : DecidableEq (XBits n) := inferInstanceAs (DecidableEq (BitVec n))

instance : Zero (XBits n) := ⟨(0#n : BitVec n)⟩
instance : Add (XBits n) := ⟨fun a b => BitVec.xor (n := n) a b⟩
instance : Neg (XBits n) := ⟨fun a => a⟩
instance : Sub (XBits n) := ⟨fun a b => BitVec.xor (n := n) a b⟩

/-- XOR makes the bit vectors an abelian group in which each element is its own negative. -/
instance : AddCommGroup (XBits n) where
  add_assoc a b c := BitVec.xor_assoc (w := n) a b c
  zero_add a := BitVec.zero_xor (w := n) (x := a)
  add_zero a := BitVec.xor_zero (w := n) (x := a)
  add_comm a b := BitVec.xor_comm (w := n) a b
  neg_add_cancel a := BitVec.xor_self (w := n) (x := a)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The bijection between bit vectors and their values as numbers. -/
def toFin : XBits n ≃ Fin (2 ^ n) := (BitVec.equivFin (m := n)).toEquiv

instance : Fintype (XBits n) := Fintype.ofEquiv (Fin (2 ^ n)) toFin.symm

/-- There are `2 ^ n` bit vectors of length `n`. -/
lemma card : Fintype.card (XBits n) = 2 ^ n := by
  rw [Fintype.card_congr toFin, Fintype.card_fin]

/-- The bijection takes the number 0 to the zero vector. -/
lemma toFin_symm_zero : toFin.symm (0 : Fin (2 ^ n)) = (0 : XBits n) := by
  show BitVec.ofFin (0 : Fin (2 ^ n)) = (0#n : BitVec n)
  apply BitVec.eq_of_toNat_eq
  simp

end XBits

variable {n : ℕ}

/-- The difference table of `P`, as an array of arrays indexed by the values of the bit
vectors. -/
def ddtArr (P : Equiv.Perm (XBits n)) : Array (Array ℕ) :=
  Array.ofFn fun i : Fin (2 ^ n) => Array.ofFn fun j : Fin (2 ^ n) =>
    ddt P (XBits.toFin.symm i) (XBits.toFin.symm j)

/-- The entry of a table at the row `i` and the column `j`, with 0 outside the table. -/
def entry (A : Array (Array ℕ)) (i j : ℕ) : ℕ := (A.getD i #[]).getD j 0

/-- Condition (★) for a table `A` with rows and columns indexed by `Fin (2 ^ n)`. -/
def StarTab (n : ℕ) (A : Array (Array ℕ)) : Prop :=
  ∀ i j : Fin (2 ^ n), i ≠ 0 → j ≠ 0 →
    ∑ k : Fin (2 ^ n), entry A i k * entry A j k ≤ 2 ^ n * (if i = j then 2 else 1)

instance (A : Array (Array ℕ)) : Decidable (StarTab n A) := by
  unfold StarTab; infer_instance

/-- The entries of `ddtArr P` are the entries of the difference table. -/
lemma entry_ddtArr (P : Equiv.Perm (XBits n)) (i j : Fin (2 ^ n)) :
    entry (ddtArr P) i j = ddt P (XBits.toFin.symm i) (XBits.toFin.symm j) := by
  simp [entry, ddtArr, Array.getD, i.isLt, j.isLt]

/-- A permutation of `XBits n` satisfies condition (★) exactly when its table does. -/
theorem star_iff_starTab (P : Equiv.Perm (XBits n)) : Star P ↔ StarTab n (ddtArr P) := by
  set e := (XBits.toFin (n := n)).symm
  have hsum : ∀ a a' : XBits n, ∑ c, ddt P a c * ddt P a' c =
      ∑ k : Fin (2 ^ n), ddt P a (e k) * ddt P a' (e k) := fun a a' =>
    (Equiv.sum_comp e (fun c => ddt P a c * ddt P a' c)).symm
  have hzero : ∀ i : Fin (2 ^ n), e i = 0 ↔ i = 0 := by
    intro i
    rw [← XBits.toFin_symm_zero, e.injective.eq_iff]
  constructor
  · intro h i j hi hj
    have := h (e i) (e j) (fun h0 => hi ((hzero i).mp h0)) (fun h0 => hj ((hzero j).mp h0))
    rw [hsum, XBits.card] at this
    simpa only [entry_ddtArr, e.injective.eq_iff] using this
  · intro h a a' ha ha'
    have hi : e.symm a ≠ 0 := fun h0 => ha (by
      rw [← e.apply_symm_apply a, h0, XBits.toFin_symm_zero])
    have hj : e.symm a' ≠ 0 := fun h0 => ha' (by rw [← e.apply_symm_apply a', h0,
      XBits.toFin_symm_zero])
    have := h (e.symm a) (e.symm a') hi hj
    simp only [entry_ddtArr, e.symm.injective.eq_iff] at this
    rw [hsum, XBits.card]
    exact this

end KeyAlternating
