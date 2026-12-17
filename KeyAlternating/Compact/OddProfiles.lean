import KeyAlternating.Compact.OddProfilesFibers
import KeyAlternating.Compact.OddProfilesMoment
import KeyAlternating.Compact.OddProfilesWords

/-!
# Selecting the cubic bit at odd widths

For each of the eight word classes we control the seven nonconstant products
of the three bit signs. Factoring off the fixed word signs gives weighted
character sums, all controlled by the same trace-zero coefficient.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)

private def weight (X : K → ℝ) (i : Fin 7) (z : K) : ℝ :=
  products (X z) (X (z+1)) (X (partner K z)) i

private lemma bit_product (X : K → ℝ) (γ z : K) (i : Fin 7) :
    let T := fun x => X x * (Even.psi hK (γ*x^3) : ℝ)
    products (T z) (T (z+1)) (T (partner K z)) i =
      weight X i z * phase hK γ (frequencies K i) z := by
  intro T
  fin_cases i <;> simp [T, products, weight, phase, frequencies, mul_add, Even.psi_add] <;> ring

include hn in
private lemma choose_bits (X : K → ℝ) (hX : Sign X) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s^2 = Fintype.card K) :
    ∃ γ : K, γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      ∀ i j k t u v, |8*(#(profile X (fun z => X z * (Even.psi hK (γ*z^3) : ℝ))
        i j k t u v) : ℝ) - #(wordClass X i j k)| ≤ 840*s := by
  let I := Bool × Bool × Bool × Fin 7
  let S := fun a : I => wordClass X a.1 a.2.1 a.2.2.1
  let W := fun a : I => weight X a.2.2.2
  let f := fun a : I => frequencies K a.2.2.2
  have hw (a : I) : Sign (W a) := fun z => products_abs (hX _) (hX _) (hX _) _
  obtain ⟨γ,hγ,htr,good⟩ := select_signed hK hn S W f (by simp [I]) hw
    (fun _ => few_frequencies _) hs hsq
  refine ⟨γ,hγ,htr,fun i j k t u v => ?_⟩
  let T := fun z => X z * (Even.psi hK (γ*z^3) : ℝ)
  have ht : Sign T := by
    intro z
    change |X z * phase hK γ (fun x => x^3) z| = 1
    rw [abs_mul, hX, phase_abs, one_mul]
  have small (l : Fin 7) :
      |∑ z ∈ wordClass X i j k, products (T z) (T (z+1)) (T (partner K z)) l| ≤ 120*s := by
    have eq (z) : products (T z) (T (z+1)) (T (partner K z)) l =
        weight X l z * phase hK γ (frequencies K l) z := bit_product hK X γ z l
    simp_rw [eq]
    exact good (i,j,k,l)
  have h := count_triple (wordClass X i j k) T (fun x => T (x+1)) (fun x => T (partner K x))
    ht (fun _ => ht _) (fun _ => ht _) small t u v
  have eq : {z ∈ wordClass X i j k | T z = pm t ∧ T (z+1) = pm u ∧ T (partner K z) = pm v} =
      profile X T i j k t u v := by
    simp only [wordClass, profile, filter_filter, and_assoc]
  rw [eq, show 7*(120*s) = 840*s by ring] at h
  exact h

include hn in
/-- The word signs may be reindexed by any permutation commuting with translation by one. -/
theorem choose_profiles_of_sign (X : K → ℝ) (hx : Sign X) (h₀ : X 0 = 1)
    (hX : ∑ x, X x = 0) (flip : ∀ x, X (x+1) = -X x) {s : ℝ}
    (hs : 2 ≤ s) (hsq : s^2 = Fintype.card K) (hW : |(∑ z, X z * X z⁻¹) - s| ≤ 4) :
    ∃ γ : K, γ ≠ 0 ∧ Gold.tr n γ = 0 ∧
      Profiles X (fun z => X z * (Even.psi hK (γ*z^3) : ℝ)) s := by
  obtain ⟨γ,hγ,htr,h⟩ := choose_bits hK hn X hx hs hsq
  refine ⟨γ,hγ,htr,fun i j k t u v => ?_⟩
  have hw := word_class_size_of_sign X hx h₀ hX flip hs hW i j k
  rw [abs_le]
  constructor <;> linarith only [hs, abs_le.mp hw, abs_le.mp (h i j k t u v)]

end KeyAlternating.CompactOdd
