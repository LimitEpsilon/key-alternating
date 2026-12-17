import KeyAlternating.Compact.OddProfilesTriple

/-!
# Three word signs from one correlation

Inversion and translation preserve the singleton sums. Translation negates
the triple product, and reindexing by the other partner determines the last
pair correlation.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- The three word signs on which the bit estimates are conditioned. -/
noncomputable def wordClass (X : K → ℝ) (i j k : Bool) :=
  univ.filter fun z => X z = pm i ∧ X z⁻¹ = pm j ∧ X (z+1)⁻¹ = pm k

omit [DecidableEq K] [CharP K 2] in
private lemma translate (f : K → ℝ) : (∑ x, f (x+1)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight (1 : K)) f

private lemma word_bias (X : K → ℝ) (h₀ : X 0 = 1) (hX : ∑ x, X x = 0)
    (flip : ∀ x, X (x+1) = -X x) {s : ℝ} (hs : 2 ≤ s)
    (hW : |(∑ z, X z * X z⁻¹) - s| ≤ 4) (i : Fin 7) :
    |∑ z, products (X z) (X z⁻¹) (X (z+1)⁻¹) i| ≤ 5*s := by
  have hy : (∑ x, X x⁻¹) = 0 := (Equiv.sum_comp (Equiv.inv K) X).trans hX
  have hz : (∑ x, X (x+1)⁻¹) = 0 := (translate (fun x => X x⁻¹)).trans hy
  have hxz : (∑ x, X x * X (x+1)⁻¹) = -∑ x, X x * X x⁻¹ := by
    have h := translate (fun x => X x * X x⁻¹)
    simp only [flip, neg_mul, sum_neg_distrib] at h
    linarith only [h]
  have hxyz : (∑ x, X x * X x⁻¹ * X (x+1)⁻¹) = 0 := by
    change (∑ x, color X x) = 0
    have h := translate (color X)
    simp only [color_forward X flip, sum_neg_distrib] at h
    linarith only [h]
  have hw : |∑ x, X x * X x⁻¹| ≤ 5*s := by
    rw [abs_le]
    constructor <;> linarith only [hs, abs_le.mp hW]
  have hu : |∑ x, X x⁻¹ * X (x+1)⁻¹| ≤ 5*s := by
    rw [correlation X flip h₀, abs_le]
    constructor <;> linarith only [hs, abs_le.mp hW]
  have small : |(0 : ℝ)| ≤ 5*s := by rw [abs_zero]; linarith
  fin_cases i
  · change |∑ x, X x| ≤ 5*s
    rwa [hX]
  · change |∑ x, X x⁻¹| ≤ 5*s
    rwa [hy]
  · change |∑ x, X (x+1)⁻¹| ≤ 5*s
    rwa [hz]
  · exact hw
  · change |∑ x, X x * X (x+1)⁻¹| ≤ 5*s
    rwa [hxz, abs_neg]
  · exact hu
  · change |∑ x, X x * X x⁻¹ * X (x+1)⁻¹| ≤ 5*s
    rwa [hxyz]

theorem word_class_size_of_sign (X : K → ℝ) (hsign : Sign X) (h₀ : X 0 = 1) (hX : ∑ x, X x = 0)
    (flip : ∀ x, X (x+1) = -X x) {s : ℝ} (hs : 2 ≤ s)
    (hW : |(∑ z, X z * X z⁻¹) - s| ≤ 4) (i j k : Bool) :
    |8*(#(wordClass X i j k) : ℝ) - Fintype.card K| ≤ 35*s := by
  have h := count_triple univ X (fun x => X x⁻¹) (fun x => X (x+1)⁻¹)
    hsign (fun _ => hsign _) (fun _ => hsign _)
    (word_bias X h₀ hX flip hs hW) i j k
  rw [card_univ, show 7*(5*s) = 35*s by ring] at h
  exact h

variable [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (b : K)
local notation "X" => (phase hK b id)

include hn in
theorem word_class_size (hb : Gold.tr n b = 1) {s : ℝ} (hs : 2 ≤ s)
    (hW : |(∑ z, X z * X z⁻¹) - s| ≤ 4) (i j k : Bool) :
    |8*(#(wordClass X i j k) : ℝ) - Fintype.card K| ≤ 35*s := by
  have hb₀ : b ≠ 0 := by intro h; simp [h, Gold.tr_zero] at hb
  have h₀ : X 0 = 1 := by simp [phase, Even.psi_eq, Gold.tr_zero]
  have hX : (∑ x, X x) = 0 := by
    simp [phase, ← Int.cast_sum, Even.sum_psi_mul hK hn, hb₀]
  have flip (x : K) : X (x+1) = -X x := by
    have one : Even.psi hK b = -1 := by simp [Even.psi_eq, hb]
    simp [phase, mul_add, Even.psi_add, one]
  exact word_class_size_of_sign X (phase_abs hK b id) h₀ hX flip hs hW i j k

end KeyAlternating.CompactOdd
