import KeyAlternating.FieldWidths
import KeyAlternating.UniformDecay
import KeyAlternating.Comparators

/-!
# A permanent reversal at every sufficiently large bit width

Use the repeated multiplier as the fast permutation and the edited inverse
as the near-minimizer. This gives a fixed cutoff with a larger gap in the
one-step norms than in the sparse-edit construction.
-/

open Filter

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n l d : ℕ} {r C : ℝ}
local notation "N" => (Fintype.card K : ℝ)

/-- The near-minimizer wins initially. From step 109 the opposite ordering
holds with a factor of at least N·2ᵏ in both metrics. -/
def PermanentReversal (n : ℕ) (A P : Equiv.Perm K) : Prop :=
  Even.Comparator n A ∧ poweredNorm P 1 = 1 ∧ poweredNorm A 1 < poweredNorm P 1 ∧
    worst A 1 < worst P 1 ∧ ∀ k : ℕ, 109 ≤ k →
      N * worst P k ≤ (1/2:ℝ)^k * worst A k ∧
      N * poweredNorm P k ≤ (1/2:ℝ)^k * poweredNorm A k

/-- Compare the given fast permutation with a near-minimizing involution. -/
theorem FastMixing.reversal {P : Equiv.Perm K} (mix : FastMixing P r l d C)
    (hK : Fintype.card K = 2^n) (hn : 21 ≤ n)
    (hc : 0 < C) (hl : l ≤ 2) (hd : 1 ≤ d) (hd' : d ≤ 9)
    (room : Room r C) (hr : 4 ≤ r) (size : N ≤ 2*r^2) (first : 1-1/r ≤ worst P 1) :
    ∃ A : Equiv.Perm K, PermanentReversal n A P := by
  obtain ⟨A,comp,_⟩ := Even.comparator hK (by omega)
  have init := Even.Comparator.one_step hK comp hn
  have one := (norm_one_iff P).mpr mix.2.1
  have b : 1/r ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hr
  have hN : 3 ≤ Fintype.card K := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have slow : 1/Real.sqrt N ≤ rate A := comp.2.1.symm ▸ norm_lower A hN
  exact ⟨A,comp,one,init.1.trans_eq one.symm,by linarith only [init,first,b],
    fun _ hk => mix.permanent hc hl hd hd' room hN size A slow hk⟩

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- Both permutations act on a single n-bit field. The quantifier over k
comes after the choice of the permutations and covers the entire tail. -/
theorem all_widths :
    ∀ᶠ n : ℕ in atTop, ∃ A P : Equiv.Perm (GaloisField 2 n), PermanentReversal n A P := by
  obtain ⟨C,hC,ev⟩ := field_even
  obtain ⟨D,hD,od⟩ := field_odd
  obtain ⟨E,hE⟩ := eventually_atTop.1 (ev.and (eventually_room C))
  obtain ⟨O,hO⟩ := eventually_atTop.1 (od.and (eventually_room D))
  filter_upwards [eventually_ge_atTop (2*(E+O+11))] with n hn
  have four (m : ℕ) (hm : 2 ≤ m) : (4:ℝ) ≤ 2^m :=
    le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hm)
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · rw [← two_mul] at hm
    subst n
    obtain ⟨⟨P,mix,first,_⟩,room⟩ := hE m (by omega)
    have hK := Gold.card_galoisField (n := 2*m) (by omega)
    have size : (Fintype.card (GaloisField 2 (2*m)):ℝ) ≤ 2*((2:ℝ)^m)^2 := by
      rw [hK,pow_mul']; push_cast
      nlinarith [sq_nonneg ((2:ℝ)^m)]
    obtain ⟨A,h⟩ := mix.reversal hK (by omega) hC (by decide) (by decide) (by decide)
      room (four m (by omega)) size first
    exact ⟨A,P,h⟩
  · subst n
    obtain ⟨⟨P,mix,first,_⟩,room⟩ := hO m (by omega)
    have hK := Gold.card_galoisField (n := 2*m+1) (by omega)
    have size : (Fintype.card (GaloisField 2 (2*m+1)):ℝ) ≤ 2*((2:ℝ)^m)^2 := by
      rw [hK,pow_succ,pow_mul']; push_cast
      exact le_of_eq (mul_comm _ _)
    obtain ⟨A,h⟩ := mix.reversal hK (by omega) hD (by decide) (by decide) (by decide)
      room (four m (by omega)) size first
    exact ⟨A,P,h⟩

end KeyAlternating.Fast
