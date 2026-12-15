import KeyAlternating.EvenConstruction

/-!
# Fast mixing with one extra bit

The sign sums determine the leading matrix in odd dimension.
Its fifth power vanishes, which gives a block length of nine.
-/

open Module
namespace KeyAlternating.Fast

lemma odd_conclusion {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Module (ZMod 2) V] (P : Equiv.Perm V) {C D r s : ℝ}
    (hN : (Fintype.card V : ℝ) = 2*r^2) (hr : 2 ≤ r) (hs : 0 < s)
    (track : Tracks P oddMap C D r s 2) (hc : 1 ≤ C) (hd : 0 < D)
    (h : threshold 5 2 C D < s) :
    let q := stepFactor 5 C s
    rate P ≤ q/r ∧ (∀ k : ℕ, 0 < k →
        worst P k ≤ C^8*D / blockFactor 5 C * s^5 * (q/r)^k) ∧
      ∀ Q : Equiv.Perm V, Star Q → ∀ a, a ≠ 0 → ∀ k : ℕ, 46 ≤ k →
        worst P k < tv (diffLaw Q k a) (unifNZ V) := by
  have hb := fast_bounds P odd_cancel track hc hd (by linarith) hs h
  exact ⟨hb.1,hb.2,fun Q hQ _ ha _ hk => odd_large P Q hN hr hs track hc hd h hQ ha hk⟩

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s L D : ℝ}
local notation "r" => (Fintype.card K : ℝ)

/-- One permutation beats every minimizer of spectral uniformity at every step from 46. -/
theorem fast_odd_of_targets (he : traceDual hK hn e e = 1) (hl : Fintype.card I = 2)
    (hbit : bit ≠ 0) (hn' : 2 ≤ n) (hs : 1 ≤ s) (hsq : s^2 = r)
    (hc : 1 ≤ D) (large : s+D < r-4)
    (sites : Changes hK d F g s L) (t : OddTargets hK d F g e bit s D)
    (bound : let B := jointConstant 6 I L D
             threshold 5 2 (Update.constant B) (16*B) < s) :
    let B := jointConstant 6 I L D
    let C := Update.constant B
    let q := stepFactor 5 C s
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      rate R ≤ q/r ∧ (∀ k : ℕ, 0 < k →
        worst R k ≤ C^8*(16*B) / blockFactor 5 C * s^5 * (q/r)^k) ∧
      ∀ Q : Equiv.Perm (K × K × I), Star Q → ∀ a, a ≠ 0 → ∀ k : ℕ, 46 ≤ k →
        worst R k < tv (diffLaw Q k a) (unifNZ (K × K × I)) := by
  obtain ⟨R,hu,track⟩ := construct_odd hK hn d F g e bit he hl hbit hn' hs hsq hc large sites t
  obtain ⟨hc',hd⟩ := joint_large 6 I L D hc
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have h2 : 2 ≤ r := by linarith only [hs,hc,large]
  refine ⟨R,hu,odd_conclusion R ?_ h2 hs' track hc' hd bound⟩
  simp only [Fintype.card_prod, hl, Nat.cast_mul, Nat.cast_ofNat]
  ring

end KeyAlternating.Fast
