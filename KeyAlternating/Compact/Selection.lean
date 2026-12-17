import KeyAlternating.Construction

/-!
# Three coefficients for the data map

The selected additive equivalence permutes the masks. The physical
permutation uses its adjoint for the trace pairing.
-/

namespace KeyAlternating.CompactSelection

open Fast

abbrev DataMap {K : Type*} [Field K] (B : K ≃+ K) := UsesDataMap B

/-- The physical word map is the trace adjoint of the polynomial on masks. -/
def CompactAdjoint {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0) (A : K ≃+ K) : Prop :=
  ∃ B : K ≃+ K, DataMap B ∧ A = transposeMap (traceDual hK hn) B

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} {hK : Fintype.card K = 2^n} {hn : n ≠ 0} {A : K ≃+ K}

/-- The three coefficients give the physical word map by inverse Frobenius powers. -/
theorem CompactAdjoint.formula (h : CompactAdjoint hK hn A) (large : 2 ≤ n) :
    ∃ b₀ b₁ b₂ : K, ∀ x, A x =
      b₀*x + (b₁*x)^(2^(n-1)) + (b₂*x)^(2^(n-2)) := by
  obtain ⟨B,⟨⟨b₀,b₁,b₂⟩,hb⟩,rfl⟩ := h
  have shift (z u : K) (k : ℕ) (hk : k ≤ n) :
      Gold.tr n (z * u^(2^(n-k))) = Gold.tr n (z^(2^k)*u) := by
    rw [← Gold.tr_pow_two_pow hK _ k, mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk,
      Gold.pow_two_pow_n hK]
  refine ⟨b₀,b₁,b₂,fun x => (traceDual hK hn).injective (LinearMap.ext fun z => ?_)⟩
  rw [traceDual_symm hK hn _ z, transpose_apply _ (traceDual_symm hK hn),
    traceDual_symm hK hn _ z]
  have ht : Gold.tr n (B z * x) =
      Gold.tr n (z * (b₀*x + (b₁*x)^(2^(n-1)) + (b₂*x)^(2^(n-2)))) := by
    have eq : B z * x = z*(b₀*x) + z^(2^1)*(b₁*x) + z^(2^2)*(b₂*x) := by
      rw [hb, dataMap]
      ring
    rw [eq, mul_add z, mul_add z]
    simp only [Gold.tr_add, shift z (b₁*x) 1 (by omega), shift z (b₂*x) 2 large]
  simp [traceDual_apply, Gold.trForm, ht]

alias select_system := Fast.select_system
alias select_family := Fast.select_family_polynomial

end KeyAlternating.CompactSelection
