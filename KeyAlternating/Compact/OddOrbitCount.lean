import KeyAlternating.Compact.OddOrbitMarkers

/-!
# Density of switch markers

The two incident edge products have the same marginal sum `W`.
The sum of their product is `4-W`, by the translation identity.
A two-sign expansion counts both choices of the requested sign.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (X : K → ℝ)

local notation "W" => (∑ z, X z * X z⁻¹)
local notation "r" => (Fintype.card K : ℝ)

private noncomputable def matched (b : Bool) : Finset K :=
  univ.filter fun z => X z * X z⁻¹ = pm b ∧ X (z+1) * X (z+1)⁻¹ = pm b

private lemma matched_count (hx : Sign X) (h₀ : X 0 = 1) (flip : ∀ z, X (z+1) = -X z)
    (b : Bool) : 4*(#(matched X b) : ℝ) = r + 2*pm b*W + (4-W) := by
  let f := fun z : K => X z * X z⁻¹
  have hf (z) : |f z| = 1 := by simp [f, abs_mul, hx _]
  have square (z : K) : X z * X z = 1 := by rw [← sq, ← sq_abs, hx, one_pow]
  have pair (z : K) : f z * f (z+1) = -(X z⁻¹ * X (z+1)⁻¹) := by
    simp only [f, flip, neg_mul, mul_neg]
    rw [mul_mul_mul_comm, square, one_mul]
  have shift : (∑ z, f (z+1)) = ∑ z, f z := Equiv.sum_comp (Equiv.addRight 1) f
  have pm_sq : pm b * pm b = 1 := by rw [← sq, ← sq_abs, pm_abs, one_pow]
  have h := sum_congr (s₁ := univ) rfl (fun z _ => indicator_pair (hf z) (hf (z+1))
    (pm_abs b) (pm_abs b))
  simp only [pair, pm_sq, one_mul, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sum_neg_distrib, shift, correlation X flip h₀] at h
  unfold matched
  dsimp [f] at h
  linarith only [h]

variable [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "H" => (univ.filter fun z : K => z+1 = partner K z)

include hK hn in
private lemma shared_count : #H ≤ 4 := by
  have g := scaled_gaps hK hn (one_ne_zero : (1:K) ≠ 0)
  refine le_trans (card_le_card ?_) g
  intro z hz
  have h := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [one_mul] using (scaled_gap_iff (one_ne_zero : (1:K) ≠ 0) z).mpr h.symm

include hK hn in
/-- Even after deleting all short orbits there are enough switches of either sign. -/
theorem enough_markers (rank : K ≃ Fin (Fintype.card K)) (hx : Sign X) (h₀ : X 0 = 1)
    (flip : ∀ z, X (z+1) = -X z) {s : ℝ} (hs : 100 ≤ s) (hsq : s^2 = r)
    (small : |W| ≤ 2*s) (b : Bool) : s ≤ #(markers rank X b) := by
  have sub : matched X b ⊆ eligible X b ∪ H := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hz).2
    by_cases h : z+1 = partner K z
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₁,h₂,h⟩)
  have bound : #(matched X b) ≤ #(markers rank X b)*6 + 4 :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (markers_cover rank X b) (shared_count hK hn)))
  have bound' : (#(matched X b) : ℝ) ≤ #(markers rank X b)*6 + 4 := by exact_mod_cast bound
  have h := matched_count X hx h₀ flip b
  have hβ : |pm b*W| ≤ 2*s := by rw [abs_mul, pm_abs, one_mul]; exact small
  nlinarith only [hs, hsq, h, bound', abs_le.mp small, abs_le.mp hβ]

end KeyAlternating.CompactOdd
