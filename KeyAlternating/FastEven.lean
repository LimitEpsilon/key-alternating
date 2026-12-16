import KeyAlternating.EvenConstruction

/-!
# Comparison with power maps in even dimension

Use the same permutation for every comparison and every step.
The power maps can use another field with the same number of blocks.
-/

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (hl : Fintype.card I = 1) {s : ℝ}
local notation "r" => (Fintype.card K : ℝ)

include hK hl in
/-- A single choice beats every minimizing power map from step 25. -/
theorem fast_even_compare (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r)
    (bound : let B := jointConstant 2 I 4 4
             threshold 2 1 (Update.constant B) (16*B) < s) :
    let B := jointConstant 2 I 4 4
    let C := Update.constant B
    let q := stepFactor 2 C s
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      rate R ≤ q/r ∧ (∀ k : ℕ, 0 < k →
        worst R k ≤ C^5*(16*B) / blockFactor 2 C * s^4 * (q/r)^k) ∧
      ∀ (L : Type) [Field L] [Fintype L] [DecidableEq L] [CharP L 2] [Module (ZMod 2) L],
        Fintype.card L = 2^(2*n) → ∀ (Q : Equiv.Perm L) (d : ℕ), (∀ x, Q x = x^d) →
        Contracts Q ((((2:ℝ)^n + 2) / Fintype.card L)^2) →
        ∀ a, a ≠ 0 → ∀ k : ℕ, 25 ≤ k → worst R k < tv (diffLaw Q k a) (unifNZ L) := by
  obtain ⟨R,hu,track,hr,hk⟩ := fast_even hK hl hn hs hsq bound
  obtain ⟨hc,hd⟩ := joint_large 2 I 4 4 (by norm_num)
  have eq : r = (2:ℝ)^n := by exact_mod_cast hK
  rw [eq] at track
  refine ⟨R,hu,hr,hk,?_⟩
  intro L _ _ _ _ _ hL Q d hp hQ a ha k hstep
  exact even_large hL (by omega) R Q (by linarith only [hs]) track hc hd bound hp hQ ha hstep

end KeyAlternating.Fast
