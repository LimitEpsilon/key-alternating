import KeyAlternating.ArrayMaps
import KeyAlternating.Expansion

/-!
# Half means of a constant array

The input equals 1 at each nonzero word in one channel of the first array.
The two unsigned half means differ only at the removed origin.
Each signed half sum vanishes before removal of the origin.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (χ : K → ℝ)
    {s : ℝ}
local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- The first array equals 1 in channel `b` except at the origin. -/
noncomputable def flat (b : I) : DataSpace K I :=
  insertWord false b (fun z => if z = 0 then 0 else 1)

/-- The two character sums needed for the signed tests. -/
structure OrthogonalHalf : Prop where
  zero : χ 0 = 1
  total : ∑ z, χ z = 0
  signed : ∑ z, bitSign ℓ z * χ z = 0

lemma orthogonal_half {a : K} (ha : a ≠ 0) (hne : a ≠ e) :
    OrthogonalHalf (traceDual hK hn e) (fun z => Even.psi hK (a*z)) := by
  have he : e+a ≠ 0 := by rw [← two_sub_eq_add, sub_ne_zero]; exact Ne.symm hne
  constructor
  · simp [Even.psi,chi]
  · simp only [← Int.cast_sum, Even.sum_psi_mul hK hn, ite_eq_right ha, Int.cast_zero]
  · simp only [bitSign_trace hK hn e, ← Int.cast_mul, ← Even.psi_add, ← add_mul, ← Int.cast_sum,
      Even.sum_psi_mul hK hn, ite_eq_right he, Int.cast_zero]

lemma half_formula (t : ZMod 2) (w : K → ℝ) :
    2 * (∑ z ∈ univ.filter (fun z => ℓ z = t), w z) =
      (∑ z, w z) + (chi t : ℝ) * ∑ z, bitSign ℓ z * w z := by
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold bitSign chi
  generalize ℓ z = u
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := or_iff_not_imp_left.mpr ZMod2_eq_one_of_ne_zero
  rcases h t with rfl|rfl <;> rcases h u with rfl|rfl <;> norm_num <;> ring

lemma flat_half (b : I) (t : ZMod 2) (w : K → ℝ) (hw : w 0 = 1) (s : ℝ) :
    half ℓ w (unpack s (flat b).1) t =
      s/(l*r) * ((∑ z, w z) + (chi t : ℝ) * (∑ z, bitSign ℓ z * w z) -
        (if t = 0 then 2 else 0)) := by
  have eq (z : K) :
      w z * (∑ c, unpack s (flat b).1 z c) = s*w z - (if z = 0 then s else 0) := by
    by_cases hz : z = 0
    · simp [hz,unpack,hw]
    rw [sum_eq_single b]
    · simp [unpack,flat,insertWord,hz,mul_comm]
    · intro i _ hi; simp [unpack,flat,insertWord,hi]
    · simp
  rw [← half_formula, half]
  simp only [eq, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_filter, mem_univ, true_and,
    map_zero]
  by_cases ht : t = 0
  · simp [ht]; ring
  simp [ht,Ne.symm ht]
  ring

lemma halfTest_flat (he : ℓ e = 1) (hχ : OrthogonalHalf ℓ χ)
    (hs : 1 ≤ s) (hsq : s^2 = r) (b : I) (i : Bool × Bool × ZMod 2) :
    |halfTest ℓ χ s (flat b) i| ≤ 2 := by
  have hl : 1 ≤ l := by exact_mod_cast Fintype.card_pos (α := I)
  have hr : 0 < r := by positivity
  have hs' : 0 < s := by linarith
  have scale : s/(l*r) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl hr.le]
  have hz (w : K → ℝ) (t : ZMod 2) : half ℓ w (unpack s (flat b).2) t = 0 := by
    simp [flat, insertWord, half, unpack]
  rcases i with ⟨_|_,_|_,t⟩
  · simp only [halfTest, Bool.false_eq_true, ite_false, and_self, ite_true,
      flat_half ℓ b _ (fun _ => 1) rfl s, mul_one, bitSign_sum ℓ e he, mul_zero, add_zero]
    have hpos : 0 ≤ s/(l*r) := by positivity
    by_cases ht : t = 0 <;> simp [ht,abs_le] <;> constructor <;> linarith
  · simp only [halfTest, Bool.false_eq_true, ite_false, ite_true, Bool.true_eq_false, and_false,
      flat_half ℓ b t χ hχ.zero s, hχ.total, hχ.signed, mul_zero, add_zero, sub_zero]
    have hpos : 0 ≤ s/(l*r) := by positivity
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · norm_num [halfTest,hz]
  · norm_num [halfTest,hz]

end KeyAlternating.Fast
