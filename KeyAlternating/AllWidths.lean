import KeyAlternating.RoundComparison
import KeyAlternating.UniformDecay
import KeyAlternating.Comparators

/-!
# Fast mixing and a permanent reversal at every sufficiently large bit width

One constant works in both parities, for the decay rate in terms of the
block count and for every finite-step bound in terms of the word count.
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

/-- Convert the word count r to the block count N ≤ 2r² in the decay rate. -/
private lemma block_scale {M : ℝ} (hr : 0 < r) (hM : 0 < M) (size : M ≤ 2*r^2)
    (hd : 1 ≤ d) :
    M^((1:ℝ)/2+(4*(d:ℝ))⁻¹) ≤ 2 * r^(1+(2*(d:ℝ))⁻¹) := by
  let x := (1:ℝ)/2+(4*(d:ℝ))⁻¹
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hx : x ≤ 1 := by
    have b : (4*(d:ℝ))⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    unfold x
    linarith
  have coef : (2:ℝ)^x ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx
  have e : (↑(2:ℕ):ℝ) * x = 1+(2*(d:ℝ))⁻¹ := by
    unfold x
    push_cast
    field_simp
    ring
  refine (Real.rpow_le_rpow hM.le size (show 0 ≤ x by unfold x; positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg r), ← Real.rpow_natCast_mul hr.le, e]
  exact mul_le_mul_of_nonneg_right coef (by positivity)

/-- Enlarge the constant once for both the decay rate and all finite-step bounds. -/
private lemma block_bounds {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] {P : Equiv.Perm V} {M A : ℝ} (mix : FastMixing P r l d C)
    (hc : 0 < C) (ha : 2*C ≤ A) (hr : 0 < r) (hM : 0 < M) (size : M ≤ 2*r^2) (hd : 1 ≤ d) :
    poweredNorm P 1 = 1 ∧ rate P ≤ A / M^((1:ℝ)/2+(4*(d:ℝ))⁻¹) ∧
      ∀ k : ℕ, 0 < k → worst P k ≤
        A * r^(((l:ℝ)+3)/2) * (A / r^(1+(2*(d:ℝ))⁻¹))^k := by
  have h : C ≤ A := by linarith
  refine ⟨(norm_one_iff P).mpr mix.2.1, mix.2.2.1.trans ?_, fun k hk => (mix.2.2.2 k hk).trans ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left (block_scale hr hM size hd) hc.le).trans ?_
    rw [← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  · have : 0 < A := hc.trans_le h
    gcongr

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- Fast mixing in terms of the bit width, with one absolute constant.
The same permutation gives the full-round pair comparison and the permanent
reversal against an involution close to the minimum one-step norm. -/
theorem fast_mixing :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      let r := (2:ℝ)^(n/2)
      let l : ℕ := if n%2 = 0 then 1 else 2
      let d : ℕ := if n%2 = 0 then 6 else 9
      ∃ P : Equiv.Perm (GaloisField 2 n), poweredNorm P 1 = 1 ∧
        rate P ≤ A / ((2:ℝ)^n)^((1:ℝ)/2+(4*(d:ℝ))⁻¹) ∧
        (∀ k : ℕ, 0 < k → worst P k ≤
          A * r^(((l:ℝ)+3)/2) * (A / r^(1+(2*(d:ℝ))⁻¹))^k) ∧
        (if n%2 = 0 then ∀ Q, Even.IsPowerMinimizer Q → BeatsFrom P Q 26
          else ∀ Q, IsMinimizer Q → BeatsFrom P Q 47) ∧
        ∃ B, PermanentReversal n B P := by
  obtain ⟨C,hC,ev⟩ := field_even
  obtain ⟨D,hD,od⟩ := field_odd
  obtain ⟨E,hE⟩ := eventually_atTop.1 (ev.and (eventually_room C))
  obtain ⟨O,hO⟩ := eventually_atTop.1 (od.and (eventually_room D))
  refine ⟨2 * max C D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*(E+O+11))] with n hn
  have four (m : ℕ) (hm : 2 ≤ m) : (4:ℝ) ≤ 2^m :=
    le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hm)
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · rw [← two_mul] at hm
    subst n
    obtain ⟨⟨P,mix,first,comp,_⟩,room⟩ := hE m (by omega)
    have hK := Gold.card_galoisField (n := 2*m) (by omega)
    have size : (Fintype.card (GaloisField 2 (2*m)):ℝ) ≤ 2*((2:ℝ)^m)^2 := by
      rw [hK,pow_mul']; push_cast
      nlinarith [sq_nonneg ((2:ℝ)^m)]
    obtain ⟨A,h⟩ := mix.reversal hK (by omega) hC (by decide) (by decide) (by decide)
      room (four m (by omega)) size first
    have b : (2:ℝ)^(2*m) ≤ 2*((2:ℝ)^m)^2 := by
      rw [hK] at size
      push_cast at size
      exact size
    obtain ⟨one,rho,dist⟩ := block_bounds mix hC
      (mul_le_mul_of_nonneg_left (le_max_left C D) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity) b (by decide)
    simp only [show (2*m)/2 = m by omega, show (2*m)%2 = 0 by omega,
      ite_true]
    exact ⟨P,one,rho,dist,fun Q hQ => beatsFrom_of_comparison P Q (j := 25) (comp Q hQ),A,h⟩
  · subst n
    obtain ⟨⟨P,mix,first,comp⟩,room⟩ := hO m (by omega)
    have hK := Gold.card_galoisField (n := 2*m+1) (by omega)
    have size : (Fintype.card (GaloisField 2 (2*m+1)):ℝ) ≤ 2*((2:ℝ)^m)^2 := by
      rw [hK,pow_succ,pow_mul']; push_cast
      exact le_of_eq (mul_comm _ _)
    obtain ⟨A,h⟩ := mix.reversal hK (by omega) hD (by decide) (by decide) (by decide)
      room (four m (by omega)) size first
    have b : (2:ℝ)^(2*m+1) ≤ 2*((2:ℝ)^m)^2 := by
      rw [hK] at size
      push_cast at size
      exact size
    obtain ⟨one,rho,dist⟩ := block_bounds mix hD
      (mul_le_mul_of_nonneg_left (le_max_right C D) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity) b (by decide)
    simp only [show (2*m+1)/2 = m by omega, show (2*m+1)%2 = 1 by omega,
      one_ne_zero, ite_false]
    exact ⟨P,one,rho,dist,fun Q hQ => beatsFrom_of_comparison P Q (j := 46) (comp Q hQ),A,h⟩

/-- Both permutations act on a single n-bit field. The quantifier over k
comes after the choice of the permutations and covers the entire tail. -/
theorem all_widths :
    ∀ᶠ n : ℕ in atTop, ∃ A P : Equiv.Perm (GaloisField 2 n), PermanentReversal n A P := by
  obtain ⟨_,_,large⟩ := fast_mixing
  filter_upwards [large] with n h
  obtain ⟨P,_,_,_,_,A,h⟩ := h
  exact ⟨A,P,h⟩

end KeyAlternating.Fast
