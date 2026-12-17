import KeyAlternating.Compact.OddDebits
import KeyAlternating.Compact.OddInitialSums
import KeyAlternating.Compact.OddRegroup

/-!
# Choosing the cutoffs for the odd-width permutation

The density estimate supplies every request. Rounding introduces an error
of at most two in a cell and eight in either ordered edge sum.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
    {X T : K → ℝ} {s : ℝ}

noncomputable def errors (X T : K → ℝ) (s : ℝ) : Errors where
  cell i j := (cellSum X T i j - cellGoal s i j) / 2
  out i := (outSum X T i - edgeGoal s i) / 4
  back j := (inSum X T j - edgeGoal (s/2) j) / 4

omit [DecidableEq K] in
private lemma request_size (h : Profiles X T s) (hx : Sign X) (ht : Sign T)
    (shift : ∀ z, X (z+1) = -X z) (hs : 1 ≤ s) (w : Slot) :
    (((errors X T s).request w).natAbs : ℝ) ≤ 200003*s := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  obtain ⟨hc,hp,hq⟩ := h.initial_sums hx ht shift hs
  apply Errors.size _ hs _ _ _ w
  · intro i j
    have h' := abs_le.mp (hc i j)
    simp only [errors,cellGoal,abs_le]
    split <;> constructor <;> linarith
  · intro i
    have h' := abs_le.mp (hp i)
    simp only [errors,edgeGoal,abs_le]
    split <;> constructor <;> linarith
  · intro j
    have h' := abs_le.mp (hq j)
    simp only [errors,edgeGoal,abs_le]
    split <;> constructor <;> linarith

theorem correct_profiles (rank : K ≃ Fin (Fintype.card K)) (h : Profiles X T s)
    (hx : Sign X) (ht : Sign T) (shift : ∀ z, X (z+1) = -X z)
    (share : ∀ z, z+1 = partner K z → T z = X z)
    (hs : 10^9 ≤ s) (hsq : s^2 = Fintype.card K) :
    ∃ c : Cuts K, GoodSums X (corrected rank X T c) s ∧
      (#(sites rank X T c) : ℝ) ≤ 2000000*s := by
  let d := errors X T s
  have pos : 1 ≤ s := by linarith
  have size : ∀ w, ((d.request w).natAbs : ℝ) ≤ 200003*s :=
    request_size h hx ht shift pos
  have enough (w : Slot) : (d.request w).natAbs ≤ #(candidates X T w (minus (d.request w))) := by
    have hd := (abs_le.mp (h w.1 w.2.1 (w.1 ^^ w.2.1) (minus (d.request w)) (fwd w) (rev w))).1
    have le : ((d.request w).natAbs : ℝ) ≤ (#(candidates X T w (minus (d.request w))) : ℝ) := by
      unfold candidates
      linarith only [size w, hd, hsq, mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ s)]
    exact_mod_cast le
  obtain ⟨c,ok⟩ := choose_cuts rank X T d.request enough
  refine ⟨c,regroup hx ?_ ?_ ?_,?_⟩
  · intro i j
    rw [ok.cells]
    have he := d.cell_error i j
    change |(cellSum X T i j - cellGoal s i j)/2 - d.cost _| ≤ 1 at he
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he]
  · intro i
    rw [ok.forward shift]
    have he := d.out_error i
    change |(outSum X T i - edgeGoal s i)/4 - d.cost _| ≤ 2 at he
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he]
  · intro j
    rw [ok.reverse shift share]
    have he := d.back_error j
    change |(inSum X T j - edgeGoal (s/2) j)/4 - d.cost _| ≤ 2 at he
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he]
  · rw [ok.total,Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Slot, 200003*s := sum_le_sum fun w _ => size w
      _ ≤ _ := by norm_num [Slot]; linarith

end KeyAlternating.CompactOdd
