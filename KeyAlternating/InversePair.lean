import KeyAlternating.Subspace
import KeyAlternating.Gold

/-!
# The one-step factor in even dimension: power maps and the inverse

Let `K` be a field with `N = h ^ 2` elements, `h = 2 ^ m`. This file shows that each permutation
of `K` that commutes with `x ↦ x ^ h` has a one-step factor of at least `((h + 2) / N) ^ 2`.
Each power map commutes with `x ↦ x ^ h`. `InverseUpper.lean` shows that the inverse map attains
this bound.

## Main definitions

* `Even.fix`: the set of `x` with `x ^ h = x`, a subfield with `h` elements.

## Main results

* `card_fix`: the set `fix` has exactly `h` elements.
* `card_fiber`: for `a ∈ fix`, exactly `h` elements `x` satisfy `x + x ^ h = a`.
* `frob_bound`: a permutation that commutes with `x ↦ x ^ h` has a one-step factor of at least
  `((h + 2) / N) ^ 2`.
* `pow_bound`: the same bound for each power permutation `x ↦ x ^ d`.
-/

open Finset Polynomial

set_option linter.unusedSectionVars false

namespace KeyAlternating.Even

open KeyAlternating.Gold

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

variable {m : ℕ}

/-- The set of `x` with `x ^ h = x`, for `h = 2 ^ m`. -/
def fix (m : ℕ) : Finset K := {x | x ^ 2 ^ m = x}

/-- The map `x ↦ x + x ^ h`. -/
def trh (m : ℕ) (x : K) : K := x + x ^ 2 ^ m

lemma mem_fix {x : K} : x ∈ fix m ↔ x ^ 2 ^ m = x := by simp [fix]

lemma fix_add {x y : K} (hx : x ∈ fix m) (hy : y ∈ fix m) : x + y ∈ fix m := by
  rw [mem_fix] at *; rw [frob_add, hx, hy]

lemma zero_mem_fix : (0 : K) ∈ fix m := by simp [fix]

/-- The set `fix` has at most `h` elements: its elements are roots of `X ^ h - X`. -/
lemma card_fix_le (hm : 1 ≤ m) : (fix m : Finset K).card ≤ 2 ^ m := by
  have h1 : 1 < 2 ^ m := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hp : (X ^ 2 ^ m - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  calc (fix m : Finset K).card ≤ (X ^ 2 ^ m - X : K[X]).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, eval_sub, eval_pow, eval_X,
          (mem_fix).mp hx, sub_self]
    _ ≤ Multiset.card (X ^ 2 ^ m - X : K[X]).roots := Multiset.toFinset_card_le _
    _ ≤ natDegree (X ^ 2 ^ m - X : K[X]) := card_roots' _
    _ = 2 ^ m := natDegree_X_pow_sub_X h1

/-- In characteristic 2, a sum is 0 exactly when the two terms are equal. -/
lemma add_eq_zero_iff_eq' (a b : K) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [add_self, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  · rintro rfl; exact add_self a

variable (hK : Fintype.card K = 2 ^ (2 * m))
include hK

/-- The map `x ↦ x + x ^ h` takes values in `fix`. -/
lemma trh_mem (x : K) : trh m x ∈ fix m := by
  rw [mem_fix, trh, frob_add, ← pow_mul, ← pow_add, show m + m = 2 * m by ring,
    pow_two_pow_n hK, add_comm]

/-- Two elements have the same image under `x ↦ x + x ^ h` exactly when their sum is in `fix`. -/
lemma trh_eq_iff (x y : K) : trh m x = trh m y ↔ x + y ∈ fix m := by
  have e : trh m x + trh m y = (x + y) + (x + y) ^ 2 ^ m := by
    simp only [trh, frob_add]; ring
  rw [← add_eq_zero_iff_eq', e, add_eq_zero_iff_eq', mem_fix, eq_comm]

/-- The set `fix` has exactly `h` elements, and each element of `fix` has exactly `h` preimages
under `x ↦ x + x ^ h`. -/
theorem card_fix_and_fiber :
    (fix m : Finset K).card = 2 ^ m ∧
      ∀ a ∈ (fix m : Finset K), #{x : K | trh m x = a} = 2 ^ m := by
  -- Each fiber over a value of the map is a translate of `fix`.
  have hfib : ∀ y : K, #{x : K | trh m x = trh m y} = (fix m : Finset K).card := by
    intro y
    refine Finset.card_bij (fun x _ => x + y) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact (trh_eq_iff hK x y).mp hx
    · intro x _ x' _ h; simpa using h
    · intro z hz
      refine ⟨z + y, ?_, by rw [add_assoc, add_self, add_zero]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [trh_eq_iff hK, add_assoc, add_self, add_zero]; exact hz
  set I := (univ : Finset K).image (trh m)
  have hcount : Fintype.card K = I.card * (fix m : Finset K).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image (trh m) univ, Finset.sum_const_nat]
    intro b hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
    exact hfib y
  have hsub : I ⊆ fix m := by
    intro b hb; obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb; exact trh_mem hK y
  have hm : 1 ≤ m := by
    by_contra h0
    have : Fintype.card K = 1 := by rw [hK]; simp [show m = 0 by omega]
    exact (Fintype.one_lt_card (α := K)).ne' this
  have hle := card_fix_le (K := K) hm
  have hI := Finset.card_le_card hsub
  rw [hK, show 2 * m = m + m by ring, pow_add] at hcount
  have hS : (fix m : Finset K).card = 2 ^ m := by
    by_contra hne
    have hlt : (fix m : Finset K).card < 2 ^ m := lt_of_le_of_ne hle hne
    have : I.card * (fix m : Finset K).card < 2 ^ m * 2 ^ m :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hI)
        (Nat.mul_lt_mul'' hlt hlt)
    omega
  have hIS : I = fix m := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hS]
    have h2 : 0 < 2 ^ m := by positivity
    rw [hS] at hcount
    have := Nat.eq_of_mul_eq_mul_right h2 hcount.symm
    omega
  refine ⟨hS, fun a ha => ?_⟩
  rw [← hIS] at ha
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ha
  rw [hfib y, hS]

/-- **Frobenius bound.** Let `P` commute with `x ↦ x ^ h`. Then each nonzero `a ∈ fix` has at
least `2 * h` inputs `x` with `P (x + a) - P x ∈ fix`. -/
theorem count_ge (P : Equiv.Perm K) (hP : ∀ x, P (x ^ 2 ^ m) = P x ^ 2 ^ m) {a : K}
    (ha : a ∈ (fix m : Finset K)) (ha0 : a ≠ 0) :
    2 * 2 ^ m ≤ #{x | P (x + a) - P x ∈ (fix m : Finset K)} := by
  obtain ⟨hS, hF⟩ := card_fix_and_fiber hK
  have hfrob_sub : ∀ u v : K, (u - v) ^ 2 ^ m = u ^ 2 ^ m - v ^ 2 ^ m := by
    intro u v
    rw [CharTwo.sub_eq_add u v, CharTwo.sub_eq_add, frob_add]
  -- The inputs in `fix` and the preimages of `a` are disjoint, and both sets qualify.
  have hdisj : Disjoint (fix m : Finset K) ({x : K | trh m x = a} : Finset K) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [trh, (mem_fix).mp hx, add_self] at hx'
    exact ha0 hx'.symm
  have hsub : (fix m : Finset K) ∪ ({x : K | trh m x = a} : Finset K) ⊆
      ({x | P (x + a) - P x ∈ (fix m : Finset K)} : Finset K) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [mem_fix, hfrob_sub, ← hP, ← hP, (mem_fix).mp (fix_add hx ha), (mem_fix).mp hx]
    · have hx' : x + x ^ 2 ^ m = a := (Finset.mem_filter.mp hx).2
      have hxa : x + a = x ^ 2 ^ m := by
        rw [← hx', ← add_assoc, add_self, zero_add]
      rw [hxa, hP, CharTwo.sub_eq_add, add_comm]
      exact trh_mem hK (P x)
  calc 2 * 2 ^ m = ((fix m : Finset K) ∪ ({x : K | trh m x = a} : Finset K)).card := by
        rw [Finset.card_union_of_disjoint hdisj, hS, hF a ha]; ring
    _ ≤ _ := Finset.card_le_card hsub

variable [Module (ZMod 2) K]

/-- **Lower bound in even dimension.** A permutation of `K` that commutes with `x ↦ x ^ h` has a
one-step factor of at least `((h + 2) / N) ^ 2`, for `m ≥ 1`. -/
theorem frob_bound (hm : 1 ≤ m) (P : Equiv.Perm K) (hP : ∀ x, P (x ^ 2 ^ m) = P x ^ 2 ^ m)
    {c : ℝ} (hc : Contracts P c) :
    (((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2 ≤ c := by
  obtain ⟨hS, -⟩ := card_fix_and_fiber hK
  have h := subspace_bound P (fix m) (2 ^ m) zero_mem_fix hS
    (by rw [hK, pow_mul']) (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm)
    (fun a ha ha0 => count_ge hK P hP ha ha0) hc
  simpa using h

/-- **Power maps.** Each power permutation `x ↦ x ^ d` of `K` has a one-step factor of at least
`((h + 2) / N) ^ 2`, for `m ≥ 1`. -/
theorem pow_bound (hm : 1 ≤ m) (P : Equiv.Perm K) {d : ℕ} (hd : ∀ x, P x = x ^ d)
    {c : ℝ} (hc : Contracts P c) :
    (((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2 ≤ c :=
  frob_bound hK hm P (fun x => by rw [hd, hd]; ring) hc

end KeyAlternating.Even
