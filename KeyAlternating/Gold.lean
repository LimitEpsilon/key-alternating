import KeyAlternating.Crooked
import KeyAlternating.RandomPerm

/-!
# The Gold maps are crooked

Let `K` be a finite field with `2 ^ n` elements, for odd `n`, and let `gcd k n = 1`. This file
shows that the Gold map `x ↦ x ^ (2 ^ k + 1)` is a crooked permutation of `K`. Then the cipher
with a Gold map satisfies the bound of `Mixing.lean`.

## Main definitions

* `Gold.tr`: the trace `x ↦ ∑ i < n, x ^ 2 ^ i` of `K`, with values in `{0, 1}`.
* `Gold.goldPerm`: the Gold map as a permutation of `K`.

## Main results

* `Gold.range_eq_ker_tr`: the image of `z ↦ z ^ 2 ^ k + z` is the kernel of the trace.
* `Gold.exists_diff_iff`: the output differences of a nonzero `a` are the `b` with
  `tr (b * (a ^ (2 ^ k + 1))⁻¹) = 1`.
* `Gold.crooked`: the Gold map is crooked.
* `Gold.star`: the Gold map satisfies condition (★).
* `Gold.pairwise`: the bound on the error of the cipher with a Gold map.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating.Gold

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-! ### The Frobenius map and the trace -/

/-- The map `x ↦ x ^ 2 ^ i` is additive. -/
lemma frob_add (x y : K) (i : ℕ) : (x + y) ^ 2 ^ i = x ^ 2 ^ i + y ^ 2 ^ i :=
  add_pow_char_pow x y 2 i

/-- In `K`, each element is its own negative. -/
lemma add_self (x : K) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- The trace of `K` for `|K| = 2 ^ n`, that is the sum of `x ^ 2 ^ i` for `i < n`. -/
def tr (n : ℕ) (x : K) : K := ∑ i ∈ range n, x ^ 2 ^ i

variable {n : ℕ}

/-- The trace is additive. -/
lemma tr_add (x y : K) : tr n (x + y) = tr n x + tr n y := by
  simp [tr, frob_add, Finset.sum_add_distrib]

/-- The trace of 0 is 0. -/
lemma tr_zero : tr n (0 : K) = 0 := by
  simp [tr]

/-- Each element `x` of `K` satisfies `x ^ 2 ^ n = x`. -/
lemma pow_two_pow_n (hK : Fintype.card K = 2 ^ n) (x : K) : x ^ 2 ^ n = x := by
  rw [← hK]; exact FiniteField.pow_card x

/-- The trace does not change under the square map. -/
lemma tr_sq (hK : Fintype.card K = 2 ^ n) (x : K) : tr n (x ^ 2) = tr n x := by
  unfold tr
  have hpow : ∀ i, (x ^ 2) ^ 2 ^ i = x ^ 2 ^ (i + 1) := fun i => by
    rw [← pow_mul, pow_succ, mul_comm]
  simp_rw [hpow]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => x ^ 2 ^ i),
      pow_two_pow_n hK, pow_zero, pow_one]

/-- The trace does not change under the map `x ↦ x ^ 2 ^ k`. -/
lemma tr_pow_two_pow (hK : Fintype.card K = 2 ^ n) (x : K) (k : ℕ) :
    tr n (x ^ 2 ^ k) = tr n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, tr_sq hK, ih]

/-- The square of the trace is the trace. -/
lemma tr_sq_self (hK : Fintype.card K = 2 ^ n) (x : K) : tr n x ^ 2 = tr n x := by
  have h := map_sum (frobenius K 2) (fun i => x ^ 2 ^ i) (range n)
  simp only [frobenius_def] at h
  calc tr n x ^ 2 = ∑ i ∈ range n, (x ^ 2 ^ i) ^ 2 := by rw [tr]; exact h
    _ = tr n (x ^ 2) := by
      unfold tr
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    _ = tr n x := tr_sq hK x

/-- The trace takes only the values 0 and 1. -/
lemma tr_eq_zero_or_one (hK : Fintype.card K = 2 ^ n) (x : K) : tr n x = 0 ∨ tr n x = 1 := by
  have h := tr_sq_self hK x
  have : tr n x * (tr n x - 1) = 0 := by rw [mul_sub, ← pow_two, h]; ring
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- For odd `n`, the trace of 1 is 1. -/
lemma tr_one (hn : Odd n) : tr n (1 : K) = 1 := by
  simp only [tr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [CharP.cast_eq_mod K 2 n, Nat.odd_iff.mp hn, Nat.cast_one]

/-- The trace is 0 on exactly half of `K`. -/
lemma card_ker_tr (hK : Fintype.card K = 2 ^ n) (hn : Odd n) :
    2 * #{y : K | tr n y = 0} = Fintype.card K := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
    (p := fun y => tr n y = 0)
  -- The map `y ↦ y + 1` takes the kernel onto the set where the trace is 1.
  have hbij : #{y : K | tr n y = 0} = #{y : K | ¬ tr n y = 0} := by
    refine Finset.card_bij (fun y _ => y + 1) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [tr_add, hy, tr_one hn]; simp
    · intro y _ y' _ h; simpa using h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases tr_eq_zero_or_one hK y with h | h
        · exact absurd h hy
        · rw [tr_add, h, tr_one hn, add_self]
      · rw [add_assoc, add_self, add_zero]
  rw [Finset.card_univ] at hsplit
  omega

/-! ### The map `z ↦ z ^ 2 ^ k + z` -/

/-- The set of `m` with `z ^ 2 ^ m = z` contains `gcd k n` when it contains `k` and `n`. -/
lemma pow_gcd (z : K) {k m : ℕ} (hk : z ^ 2 ^ k = z) (hm : z ^ 2 ^ m = z) :
    z ^ 2 ^ Nat.gcd k m = z := by
  -- The property `S j` is closed under sums, multiples and differences.
  let S : ℕ → Prop := fun j => z ^ 2 ^ j = z
  have hadd : ∀ i j, S i → S j → S (i + j) := by
    intro i j hi hj
    show z ^ 2 ^ (i + j) = z
    rw [pow_add, pow_mul, hi, hj]
  have hmul : ∀ i t, S i → S (i * t) := by
    intro i t hi
    induction t with
    | zero => show z ^ 2 ^ (i * 0) = z; simp
    | succ t ih => rw [Nat.mul_succ]; exact hadd _ _ ih hi
  have hsub : ∀ i d, S i → S (i + d) → S d := by
    intro i d hi hid
    show z ^ 2 ^ d = z
    calc z ^ 2 ^ d = (z ^ 2 ^ i) ^ 2 ^ d := by rw [hi]
      _ = z ^ 2 ^ (i + d) := by rw [pow_add, pow_mul]
      _ = z := hid
  have key : ∀ a b, S a → S b → S (Nat.gcd a b) := by
    intro a b
    induction a, b using Nat.gcd.induction with
    | H0 b => intro _ hb; rwa [Nat.gcd_zero_left]
    | H1 a b ha ih =>
      intro hsa hsb
      rw [Nat.gcd_rec]
      apply ih _ hsa
      have hb : S (a * (b / a) + b % a) := by rwa [Nat.div_add_mod]
      exact hsub _ _ (hmul _ _ hsa) hb
  exact key k m hk hm

/-- For `gcd k n = 1`, the only solutions of `z ^ 2 ^ k = z` are 0 and 1. -/
lemma eq_zero_or_one_of_pow (hK : Fintype.card K = 2 ^ n) {k : ℕ} (hkn : Nat.gcd k n = 1)
    {z : K} (hz : z ^ 2 ^ k = z) : z = 0 ∨ z = 1 := by
  have h := pow_gcd z hz (pow_two_pow_n hK z)
  rw [hkn, pow_one] at h
  have : z * (z - 1) = 0 := by rw [mul_sub, ← pow_two, h]; ring
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The image of `z ↦ z ^ 2 ^ k + z` has half of the elements of `K`. -/
lemma card_range (hK : Fintype.card K = 2 ^ n) {k : ℕ} (hkn : Nat.gcd k n = 1) :
    2 * #(univ.image fun z : K => z ^ 2 ^ k + z) = Fintype.card K := by
  set L : K → K := fun z => z ^ 2 ^ k + z
  have hfib : ∀ y ∈ univ.image L, #{z : K | L z = y} = 2 := by
    intro y hy
    obtain ⟨z₀, -, rfl⟩ := Finset.mem_image.mp hy
    have hne : z₀ ≠ z₀ + 1 := by intro h; simp at h
    rw [← Finset.card_pair hne]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hz
      -- `L` is additive, so `L (z + z₀) = 0`, and `z + z₀` is 0 or 1.
      have h0 : (z + z₀) ^ 2 ^ k = z + z₀ := by
        have : L z + L z₀ = 0 := by rw [hz, add_self]
        simp only [L, frob_add] at this ⊢
        linear_combination this - add_self z - add_self z₀
      rcases eq_zero_or_one_of_pow hK hkn h0 with h | h
      · left; linear_combination h - (add_self z₀)
      · right; linear_combination h - (add_self z₀)
    · rintro (rfl | rfl)
      · rfl
      · simp only [L, frob_add, one_pow]
        linear_combination (add_self (1 : K))
  have := Finset.card_eq_sum_card_image L (univ : Finset K)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at this
  linarith

/-- The image of `z ↦ z ^ 2 ^ k + z` is the kernel of the trace, for odd `n` and
`gcd k n = 1`. -/
theorem range_eq_ker_tr (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ}
    (hkn : Nat.gcd k n = 1) :
    univ.image (fun z : K => z ^ 2 ^ k + z) = ({y : K | tr n y = 0} : Finset K) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tr_add, tr_pow_two_pow hK, add_self]
  · have h1 := card_range hK hkn
    have h2 := card_ker_tr hK hn
    omega

/-! ### The Gold map -/

/-- The Gold map `x ↦ x ^ (2 ^ k + 1)`. -/
def gold (k : ℕ) (x : K) : K := x ^ (2 ^ k + 1)

/-- The output difference of the Gold map in terms of `z = u / a`. -/
lemma gold_diff (k : ℕ) (a z : K) :
    gold k (a * z + a) - gold k (a * z) = a ^ (2 ^ k + 1) * (z ^ 2 ^ k + z + 1) := by
  simp only [gold]
  have h1 : (a * z + a) ^ 2 ^ k = a ^ 2 ^ k * z ^ 2 ^ k + a ^ 2 ^ k := by
    rw [frob_add, mul_pow]
  rw [pow_succ, h1, pow_succ, mul_pow, pow_succ]
  ring

/-- For a nonzero `a`, the output differences of the Gold map are the `b` with
`tr (b * (a ^ (2 ^ k + 1))⁻¹) = 1`. -/
theorem exists_diff_iff (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ}
    (hkn : Nat.gcd k n = 1) {a : K} (ha : a ≠ 0) (b : K) :
    (∃ u, gold k (u + a) - gold k u = b) ↔ tr n (b * (a ^ (2 ^ k + 1))⁻¹) = 1 := by
  have hc : a ^ (2 ^ k + 1) ≠ 0 := pow_ne_zero _ ha
  constructor
  · rintro ⟨u, rfl⟩
    have hu : u = a * (u * a⁻¹) := by field_simp
    rw [hu, gold_diff, mul_comm, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, tr_add, tr_add,
      tr_pow_two_pow hK, add_self, zero_add, tr_one hn]
  · intro hb
    -- `b * c + 1` is in the kernel of the trace, so it is `z ^ 2 ^ k + z` for some `z`.
    have hmem : b * (a ^ (2 ^ k + 1))⁻¹ + 1 ∈ univ.image (fun z : K => z ^ 2 ^ k + z) := by
      rw [range_eq_ker_tr hK hn hkn]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [tr_add, hb, tr_one hn, add_self]
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
    refine ⟨a * z, ?_⟩
    rw [gold_diff, hz, add_assoc, add_self, add_zero]
    field_simp

/-- The Gold map is injective, for odd `n` and `gcd k n = 1`. -/
lemma gold_injective (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ}
    (hkn : Nat.gcd k n = 1) : Function.Injective (gold (K := K) k) := by
  intro x y h
  by_contra hxy
  have ha : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have := (exists_diff_iff hK hn hkn ha 0).mp ⟨x, by rw [add_sub_cancel, h, sub_self]⟩
  rw [zero_mul, tr_zero] at this
  exact zero_ne_one this

/-- The Gold map as a permutation of `K`, for odd `n` and `gcd k n = 1`. -/
noncomputable def goldPerm (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ}
    (hkn : Nat.gcd k n = 1) : Equiv.Perm K :=
  Equiv.ofBijective (gold k) (gold_injective hK hn hkn).bijective_of_finite

/-- The linear form `b ↦ tr (b * c)` of `K`, with values in `ZMod 2`. -/
noncomputable def trForm (hK : Fintype.card K = 2 ^ n) (c : K) : K →+ ZMod 2 where
  toFun b := if tr n (b * c) = 0 then 0 else 1
  map_zero' := by simp [tr_zero]
  map_add' b b' := by
    rw [add_mul, tr_add]
    rcases tr_eq_zero_or_one hK (b * c) with h | h <;>
      rcases tr_eq_zero_or_one hK (b' * c) with h' | h' <;>
      simp [h, h', add_self]

variable [Module (ZMod 2) K]

/-- The Gold map is crooked, for odd `n` and `gcd k n = 1`. -/
theorem crooked (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ} (hkn : Nat.gcd k n = 1) :
    Crooked (goldPerm hK hn hkn) := by
  intro a ha
  refine ⟨(trForm hK (a ^ (2 ^ k + 1))⁻¹).toZModLinearMap 2, fun b => ?_⟩
  have := exists_diff_iff hK hn hkn ha b
  simp only [goldPerm, Equiv.ofBijective_apply]
  rw [this, AddMonoidHom.coe_toZModLinearMap]
  simp only [trForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rcases tr_eq_zero_or_one hK (b * (a ^ (2 ^ k + 1))⁻¹) with h | h <;> simp [h]

/-- The Gold map satisfies condition (★), for odd `n` and `gcd k n = 1`. -/
theorem star (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ} (hkn : Nat.gcd k n = 1) :
    Star (goldPerm hK hn hkn) :=
  (crooked hK hn hkn).star

/-- The cipher with `r + 1` rounds and a Gold map on a field with `2 ^ n` elements, `n` odd,
is pairwise independent with error `1 / 2 * √((2 ^ n - 2) / (2 ^ n) ^ r)`. The statement
compares the two outputs with the outputs of a uniform random permutation. -/
theorem pairwise (hK : Fintype.card K = 2 ^ n) (hn : Odd n) {k : ℕ} (hkn : Nat.gcd k n = 1)
    (r : ℕ) {x x' : K} (hx : x ≠ x') :
    tv (law fun Ks : Fin (r + 1) → K =>
          (cipher (goldPerm hK hn hkn) (r + 1) Ks x, cipher (goldPerm hK hn hkn) (r + 1) Ks x'))
        (law fun π : Equiv.Perm K => (π x, π x')) ≤
      1 / 2 * Real.sqrt (((2 : ℝ) ^ n - 2) / ((2 : ℝ) ^ n) ^ r) := by
  have h := almost_pairwise_independent (goldPerm hK hn hkn) (star hK hn hkn) r hx
  rw [hK] at h
  simpa using h

end KeyAlternating.Gold

namespace KeyAlternating.Gold

/-! ### The field `GaloisField 2 n` -/

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- The field `GaloisField 2 n` has `2 ^ n` elements for `n ≠ 0`. -/
lemma card_galoisField {n : ℕ} (hn : n ≠ 0) : Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 2 n hn

/-- The cipher with `r + 1` rounds and the Gold map `x ↦ x ^ (2 ^ k + 1)` on `GaloisField 2 n`,
for odd `n` and `gcd k n = 1`, is pairwise independent with error
`1 / 2 * √((2 ^ n - 2) / (2 ^ n) ^ r)`. -/
theorem pairwise_galoisField {n k : ℕ} (hn : Odd n) (hkn : Nat.gcd k n = 1) (r : ℕ)
    {x x' : GaloisField 2 n} (hx : x ≠ x') :
    let P := goldPerm (card_galoisField (by rintro rfl; exact absurd hn (by decide))) hn hkn
    tv (law fun Ks : Fin (r + 1) → GaloisField 2 n =>
          (cipher P (r + 1) Ks x, cipher P (r + 1) Ks x'))
        (law fun π : Equiv.Perm (GaloisField 2 n) => (π x, π x')) ≤
      1 / 2 * Real.sqrt (((2 : ℝ) ^ n - 2) / ((2 : ℝ) ^ n) ^ r) :=
  pairwise _ hn hkn r hx

end KeyAlternating.Gold
