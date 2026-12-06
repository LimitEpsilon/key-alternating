import KeyAlternating.Gap
import KeyAlternating.ExamplesFast

/-!
# The one-step factor does not rank the permutations

This file shows that the one-step factor of `Optimal.lean` does not rank the permutations by
their actual error. The example is `x ↦ x ^ 57` on 𝔽₁₂₈. It does not satisfy condition (★), so
by `Gap.lean` its one-step factor is at least `(N + 4 * √2) / N ^ 2`. But after 4 steps
of the difference chain its excess is smaller than the excess of each permutation with
condition (★), from each start. Its error is also smaller than the error of the cube map.

## Main definitions

* `cnt`: the number of round-key lists that give each output difference.
* `cntArr`: the same numbers as an array, computed by products of the difference table.

## Main results

* `diffLaw_eq_cnt`: the difference chain is the count `cnt` divided by `N ^ r`.
* `pow57_contracts_ge`: the one-step factor of `x ^ 57` is at least `(N + 4 * √2) / N ^ 2`.
* `pow57_excess_lt_star`: after 4 steps, the excess of `x ^ 57` is smaller than the excess of
  each permutation with condition (★).
* `pow57_tv_lt_cube`: after 3 and after 5 rounds, the error of `x ^ 57` is smaller than the
  error of the cube map, for all inputs.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

section Count

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

/-- The number of lists of `r` round keys that take the difference `a` to the difference `b`,
computed with the difference table. -/
def cnt (P : Equiv.Perm G) : ℕ → G → G → ℕ
  | 0, a, b => if a = b then 1 else 0
  | r + 1, a, b => ∑ c, cnt P r a c * ddt P c b

/-- The difference chain after `r` steps is the count `cnt` divided by `N ^ r`. -/
lemma diffLaw_eq_cnt (P : Equiv.Perm G) (r : ℕ) (a b : G) :
    diffLaw P r a b = cnt P r a b / N ^ r := by
  have hpos := card_pos (G := G)
  induction r generalizing b with
  | zero => by_cases h : a = b <;> simp [diffLaw, cnt, h]
  | succ r ih =>
    simp only [diffLaw, cnt, ih, kernel_eq, Nat.cast_sum, Nat.cast_mul, pow_succ]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp

/-- The excess after `r` steps in terms of the count. -/
lemma excess_eq_cnt (P : Equiv.Perm G) (r : ℕ) (a : G) :
    (N - 1) * coll (diffLaw P r a) - 1 =
      ((N - 1) * ∑ b, (cnt P r a b : ℝ) ^ 2 - N ^ (2 * r)) / N ^ (2 * r) := by
  have hpos := card_pos (G := G)
  simp only [coll, diffLaw_eq_cnt, div_pow, ← Finset.sum_div, ← pow_mul, mul_comm r 2]
  field_simp

/-- The error after `r` steps in terms of the count, for a nonzero start. -/
lemma tv_eq_cnt (P : Equiv.Perm G) (r : ℕ) {a : G} (ha : a ≠ 0) :
    tv (diffLaw P r a) (unifNZ G) =
      (∑ b, if b = 0 then (0 : ℝ) else |(cnt P r a b : ℝ) * (N - 1) - N ^ r|)
        / (2 * ((N - 1) * N ^ r)) := by
  have hpos := card_pos (G := G)
  have hN : (2 : ℝ) ≤ N := by
    have := Fintype.one_lt_card_iff.mpr ⟨(0 : G), a, Ne.symm ha⟩
    exact_mod_cast this
  have hm : (0 : ℝ) < N - 1 := by linarith
  unfold tv
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0
  · subst hb
    rw [ite_eq_left rfl, diffLaw_zero_of_ne P r ha]
    simp [unifNZ]
  · rw [ite_eq_right hb]
    simp only [unifNZ, hb, ite_false, diffLaw_eq_cnt]
    have : (cnt P r a b : ℝ) / N ^ r - 1 / (N - 1) =
        ((cnt P r a b : ℝ) * (N - 1) - N ^ r) / ((N - 1) * N ^ r) := by
      field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hm (by positivity))]
    field_simp

end Count

section Arrays

variable {n : ℕ}

/-- The identity matrix of size `2 ^ n`, as an array of arrays. -/
def idArr (n : ℕ) : Array (Array ℕ) :=
  Array.ofFn fun i : Fin (2 ^ n) => Array.ofFn fun j : Fin (2 ^ n) => if i = j then 1 else 0

/-- The product of two matrices of size `2 ^ n`, as arrays of arrays. -/
def mulArr (n : ℕ) (A B : Array (Array ℕ)) : Array (Array ℕ) :=
  Array.ofFn fun i : Fin (2 ^ n) => Array.ofFn fun j : Fin (2 ^ n) =>
    ∑ k : Fin (2 ^ n), entry A i k * entry B k j

/-- The counts `cnt P r` as an array, computed by `r` products with the difference table. -/
def cntArr (P : Equiv.Perm (XBits n)) : ℕ → Array (Array ℕ)
  | 0 => idArr n
  | r + 1 => mulArr n (cntArr P r) (ddtArr P)

lemma entry_mulArr (A B : Array (Array ℕ)) (i j : Fin (2 ^ n)) :
    entry (mulArr n A B) i j = ∑ k : Fin (2 ^ n), entry A i k * entry B k j := by
  simp [entry, mulArr, Array.getD, i.isLt, j.isLt]

/-- The entries of `cntArr P r` are the counts `cnt P r`. -/
lemma entry_cntArr (P : Equiv.Perm (XBits n)) (r : ℕ) (i j : Fin (2 ^ n)) :
    entry (cntArr P r) i j = cnt P r (XBits.toFin.symm i) (XBits.toFin.symm j) := by
  induction r generalizing j with
  | zero =>
    simp only [cntArr, cnt, XBits.toFin.symm.injective.eq_iff]
    simp [entry, idArr, Array.getD, i.isLt, j.isLt]
  | succ r ih =>
    rw [cntArr, entry_mulArr, cnt]
    simp_rw [ih, entry_ddtArr]
    exact Equiv.sum_comp XBits.toFin.symm
      (fun c => cnt P r (XBits.toFin.symm i) c * ddt P c (XBits.toFin.symm j))

/-- After `r` steps, the excess from each nonzero start is less than `(N - 2) / N ^ r`.
The statement uses natural numbers and a table `A` of counts. -/
def ExcessLt (n r : ℕ) (A : Array (Array ℕ)) : Prop :=
  ∀ i : Fin (2 ^ n), i ≠ 0 →
    (2 ^ n - 1) * ∑ k : Fin (2 ^ n), entry A i k ^ 2 < (2 ^ n - 2) * (2 ^ n) ^ r + (2 ^ n) ^ (2 * r)

instance (n r : ℕ) (A : Array (Array ℕ)) : Decidable (ExcessLt n r A) := by
  unfold ExcessLt; infer_instance

/-- The numerator of twice the error from the start `i`, for a table `A` of counts. -/
def tvNum (n r : ℕ) (A : Array (Array ℕ)) (i : Fin (2 ^ n)) : ℕ :=
  ∑ k : Fin (2 ^ n), if k = 0 then 0 else
    (((entry A i k * (2 ^ n - 1) : ℕ) : ℤ) - (((2 ^ n) ^ r : ℕ) : ℤ)).natAbs

/-- From each nonzero start, the error for the table `A` is smaller than the error for the
table `B` from each nonzero start. -/
def TvLt (n r : ℕ) (A B : Array (Array ℕ)) : Prop :=
  ∀ i j : Fin (2 ^ n), i ≠ 0 → j ≠ 0 → tvNum n r A i < tvNum n r B j

instance (n r : ℕ) (A B : Array (Array ℕ)) : Decidable (TvLt n r A B) := by
  unfold TvLt; infer_instance

/-- The error from a nonzero start is `tvNum` divided by `2 * (N - 1) * N ^ r`. -/
lemma tv_eq_tvNum (P : Equiv.Perm (XBits n)) (r : ℕ) (i : Fin (2 ^ n)) (hi : i ≠ 0) :
    tv (diffLaw P r (XBits.toFin.symm i)) (unifNZ (XBits n)) =
      (tvNum n r (cntArr P r) i : ℝ) / (2 * (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n) ^ r)) := by
  have ha : XBits.toFin.symm i ≠ (0 : XBits n) := by
    rw [← XBits.toFin_symm_zero]; exact fun h => hi (XBits.toFin.symm.injective h)
  rw [tv_eq_cnt P r ha]
  have hcard : (Fintype.card (XBits n) : ℝ) = 2 ^ n := by rw [XBits.card]; push_cast; ring
  rw [hcard, tvNum, Nat.cast_sum]
  congr 1
  rw [← Equiv.sum_comp XBits.toFin.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : XBits.toFin.symm k = (0 : XBits n) ↔ k = 0 := by
    rw [← XBits.toFin_symm_zero, XBits.toFin.symm.injective.eq_iff]
  by_cases h0 : k = 0
  · simp [h0, XBits.toFin_symm_zero]
  · rw [ite_eq_right ((not_congr hk).mpr h0), ite_eq_right h0, entry_cntArr, Nat.cast_natAbs]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ n)]
    rfl

end Arrays

namespace Reversal

open KeyAlternating.Examples KeyAlternating.ExamplesFast

/-! ### Two permutations of 𝔽₁₂₈, `poly = X⁷ + X + 1` -/

/-- The table of `x ↦ x ^ 57` on 𝔽₁₂₈. -/
def tbl57 : Array (XBits 7) := tabulate (powX 7 0b10000011 57)

/-- The table of `x ↦ x ^ 78` on 𝔽₁₂₈, the inverse of `x ↦ x ^ 57`. -/
def tbl78 : Array (XBits 7) := tabulate (powX 7 0b10000011 78)

/-- The map `x ↦ x ^ 57` of 𝔽₁₂₈. It is a Kasami power map. -/
def pow57 : Equiv.Perm (XBits 7) where
  toFun := lookup tbl57
  invFun := lookup tbl78
  left_inv := by intro v; revert v; native_decide
  right_inv := by intro v; revert v; native_decide

/-- The table gives the map `x ↦ x ^ 57`. -/
theorem pow57_apply : ∀ x, pow57 x = powX 7 0b10000011 57 x := by native_decide

/-- The table of `x ↦ x ^ 3` on 𝔽₁₂₈. -/
def tbl3 : Array (XBits 7) := tabulate (powX 7 0b10000011 3)

/-- The table of `x ↦ x ^ 85` on 𝔽₁₂₈, the inverse of `x ↦ x ^ 3`. -/
def tbl85 : Array (XBits 7) := tabulate (powX 7 0b10000011 85)

/-- The cube map of 𝔽₁₂₈. -/
def cube7 : Equiv.Perm (XBits 7) where
  toFun := lookup tbl3
  invFun := lookup tbl85
  left_inv := by intro v; revert v; native_decide
  right_inv := by intro v; revert v; native_decide

/-- The table gives the map `x ↦ x ^ 3`. -/
theorem cube7_apply : ∀ x, cube7 x = powX 7 0b10000011 3 x := by native_decide

/-- The cube map of 𝔽₁₂₈ satisfies condition (★). -/
theorem star_cube7 : Star cube7 := (star_iff_starTab _).mpr (by native_decide)

/-- The map `x ↦ x ^ 57` of 𝔽₁₂₈ does not satisfy condition (★). -/
theorem not_star_pow57 : ¬ Star pow57 := by
  rw [star_iff_starTab]; native_decide

local notation "N" => (Fintype.card (XBits 7) : ℝ)

/-- The one-step factor of `x ^ 57` is at least `(N + 4 * √2) / N ^ 2`. Each permutation with
condition (★) has the one-step factor `1 / N`. -/
theorem pow57_contracts_ge {c : ℝ} (hc : Contracts pow57 c) : (N + 4 * Real.sqrt 2) / N ^ 2 ≤ c :=
  gap pow57 (by rw [XBits.card]; norm_num) (by rw [XBits.card]; norm_num) not_star_pow57 hc

/-- The excess check for `x ^ 57` after 4 steps. -/
theorem excessLt_pow57 : ExcessLt 7 4 (cntArr pow57 4) := by native_decide

/-- Compare the excess after 4 steps, from any nonzero starts. The excess of `x ^ 57` is smaller
than the excess of each permutation with condition (★). -/
theorem pow57_excess_lt_star (Q : Equiv.Perm (XBits 7)) (hQ : Star Q) {a a' : XBits 7}
    (ha : a ≠ 0) (ha' : a' ≠ 0) :
    (N - 1) * coll (diffLaw pow57 4 a) - 1 < (N - 1) * coll (diffLaw Q 4 a') - 1 := by
  rw [excess_eq_of_star Q hQ 4 ha', excess_eq_cnt]
  have hN : N = 128 := by rw [XBits.card]; norm_num
  have hi : XBits.toFin a ≠ 0 := by
    intro h; apply ha
    rw [← XBits.toFin.symm_apply_apply a, h, XBits.toFin_symm_zero]
  have h := excessLt_pow57 (XBits.toFin a) hi
  simp only [entry_cntArr, Equiv.symm_apply_apply] at h
  set S := ∑ k : Fin (2 ^ 7), cnt pow57 4 a (XBits.toFin.symm k) ^ 2 with hS
  have hsum : ∑ b, (cnt pow57 4 a b : ℝ) ^ 2 = (S : ℝ) := by
    rw [hS]; push_cast
    exact (Equiv.sum_comp XBits.toFin.symm (fun b => (cnt pow57 4 a b : ℝ) ^ 2)).symm
  have h' : 127 * S < 126 * 128 ^ 4 + 128 ^ 8 := by
    have e1 : (2 : ℕ) ^ 7 - 1 = 127 := by norm_num
    have e2 : (2 : ℕ) ^ 7 - 2 = 126 := by norm_num
    have e3 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [e1, e2, e3] at h
    exact h
  have hreal : (127 : ℝ) * S < 126 * 128 ^ 4 + 128 ^ 8 := by exact_mod_cast h'
  rw [hsum, hN]
  generalize (S : ℝ) = s at hreal ⊢
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : (128 - 1) * s - 128 ^ (2 * 4) < 126 * 128 ^ 4 := by norm_num at hreal ⊢; linarith
  calc ((128 - 1) * s - 128 ^ (2 * 4)) * 128 ^ 4 < 126 * 128 ^ 4 * 128 ^ 4 :=
        mul_lt_mul_of_pos_right key (by positivity)
    _ = (128 - 2) * 128 ^ (2 * 4) := by norm_num

/-- The error check for 3 rounds, that is 2 steps. -/
theorem tvLt_two : TvLt 7 2 (cntArr pow57 2) (cntArr cube7 2) := by native_decide

/-- The error check for 5 rounds, that is 4 steps. -/
theorem tvLt_four : TvLt 7 4 (cntArr pow57 4) (cntArr cube7 4) := by native_decide

/-- Take `r = 2` or `r = 4`, that is 3 or 5 rounds. Then the error of `x ^ 57` is smaller than
the error of the cube map, for all distinct inputs. -/
theorem pow57_tv_lt_cube (r : ℕ) (hr : r = 2 ∨ r = 4) {x x' y y' : XBits 7} (hx : x ≠ x')
    (hy : y ≠ y') :
    tv (law fun K : Fin (r + 1) → XBits 7 =>
          (cipher pow57 (r + 1) K x, cipher pow57 (r + 1) K x')) (unifPair (XBits 7)) <
      tv (law fun K : Fin (r + 1) → XBits 7 =>
          (cipher cube7 (r + 1) K y, cipher cube7 (r + 1) K y')) (unifPair (XBits 7)) := by
  have h : TvLt 7 r (cntArr pow57 r) (cntArr cube7 r) := by
    rcases hr with rfl | rfl
    exacts [tvLt_two, tvLt_four]
  rw [tv_pair_eq, tv_pair_eq]
  have hne : ∀ {u v : XBits 7}, u ≠ v → XBits.toFin (v - u) ≠ 0 := by
    intro u v huv h
    apply huv
    have : v - u = 0 := by
      rw [← XBits.toFin.symm_apply_apply (v - u), h, XBits.toFin_symm_zero]
    exact (sub_eq_zero.mp this).symm
  have e1 := tv_eq_tvNum pow57 r (XBits.toFin (x' - x)) (hne hx)
  have e2 := tv_eq_tvNum cube7 r (XBits.toFin (y' - y)) (hne hy)
  rw [Equiv.symm_apply_apply] at e1 e2
  rw [e1, e2]
  have hlt := h _ _ (hne hx) (hne hy)
  have hlt' : (tvNum 7 r (cntArr pow57 r) (XBits.toFin (x' - x)) : ℝ) <
      tvNum 7 r (cntArr cube7 r) (XBits.toFin (y' - y)) := by exact_mod_cast hlt
  exact div_lt_div_of_pos_right hlt' (by positivity)

end Reversal

end KeyAlternating
