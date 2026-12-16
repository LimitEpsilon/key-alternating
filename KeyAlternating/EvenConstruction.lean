import KeyAlternating.AdjustTag
import KeyAlternating.Construction

/-!
# Fast mixing in even dimension

The initial mask and the swaps give a tag permutation for every sufficiently large word size.
The same permutation of blocks gives the bounds on the spectral radius and the distance at each step.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (hl : Fintype.card I = 1) {s : ℝ}
local notation "r" => (Fintype.card K : ℝ)

include hl hK in
/-- The swaps change at most four times the square root of the word count. -/
theorem even_tracks_repeated (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r) :
    let B := jointConstant 2 I 4 4
    ∃ R : Equiv.Perm (K × K × I), IsRepeated R ∧ (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R evenMap (Update.constant B) (16*B) r s 1 := by
  have hn' : n ≠ 0 := by omega
  obtain ⟨e,he,small⟩ := initial_even hK hn' (by linarith : 0 < s) hsq
  let ℓ := traceDual hK hn' e
  have nz : ℓ ≠ 0 := by
    intro h
    change ℓ e = 1 at he
    simp [h] at he
  let m := ⌈s⌉₊
  have lb : s ≤ (m:ℝ) := Nat.le_ceil _
  have ub : (m:ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith)
  change |tagCorrelation ℓ (Even.invPerm K)| ≤ 2*s at small
  obtain ⟨F,S,hS,same,hc⟩ := adjust_correlation ℓ (Even.invPerm K) nz
    (by linarith : 0 ≤ s) m (by nlinarith)
    (by rw [abs_le]; constructor <;> linarith [abs_le.mp small])
  let d := (Module.finBasis (ZMod 2) I).toDualEquiv.toAddEquiv
  let g := fun _ : K => (0:I)
  have sub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hl.le
  have sites : Changes hK d F g s 4 := by
    refine ⟨S,1,1,one_ne_zero,one_ne_zero,?_,fun b x hx => ⟨by rw [one_mul]; exact same x hx,fun hb => (hb (sub.elim _ _)).elim⟩⟩
    have hh : (#S:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hS
    linarith
  exact construct_even_repeated hK hn' d F g e he hl hn (by linarith) hsq
    (by norm_num : (1:ℝ) ≤ 4) (by nlinarith) sites (by rw [amplitude_zero hK hn']; exact hc)

lemma joint_large (m : ℕ) (I : Type*) [Fintype I] (L D : ℝ) (hd : 1 ≤ D) :
    let B := jointConstant m I L D
    1 ≤ Update.constant B ∧ 0 < 16*B := by
  have big : 1 ≤ jointConstant m I L D := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    unfold tolerance
    nlinarith
  exact ⟨big.trans ((le_max_left _ _).trans (le_max_left _ _)), by linarith⟩

include hl hK in
/-- The even permutation has one-step norm one and an all-time bound with block length six. -/
theorem fast_even_repeated (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r)
    (large : let B := jointConstant 2 I 4 4
             threshold 2 1 (Update.constant B) (16*B) < s) :
    let B := jointConstant 2 I 4 4
    let C := Update.constant B
    let q := stepFactor 2 C s
    ∃ R : Equiv.Perm (K × K × I), IsRepeated R ∧ (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R evenMap C (16*B) r s 1 ∧ rate R ≤ q/r ∧ ∀ k : ℕ, 0 < k →
        worst R k ≤ C^5*(16*B) / blockFactor 2 C * s^4 * (q/r)^k := by
  obtain ⟨R,form,hu,track⟩ := even_tracks_repeated hK hl hn hs hsq
  obtain ⟨hc,hd⟩ := joint_large 2 I 4 4 (by norm_num)
  exact ⟨R,form,hu,track,fast_bounds R even_cancel track hc hd (by positivity) (by linarith) large⟩

include hl hK in
/-- For even widths the single Walsh estimate suffices to start the recurrence. -/
theorem even_tracks (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r) :
    let B := jointConstant 2 I 4 4
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R evenMap (Update.constant B) (16*B) r s 1 := by
  obtain ⟨R,_,rest⟩ := even_tracks_repeated hK hl hn hs hsq
  exact ⟨R,rest⟩

include hl hK in
/-- The same permutation gives the bound on the decay rate and the bound at each step. -/
theorem fast_even (hn : 2 ≤ n) (hs : 10 ≤ s) (hsq : s^2 = r)
    (large : let B := jointConstant 2 I 4 4
             threshold 2 1 (Update.constant B) (16*B) < s) :
    let B := jointConstant 2 I 4 4
    let C := Update.constant B
    let q := stepFactor 2 C s
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      Tracks R evenMap C (16*B) r s 1 ∧ rate R ≤ q/r ∧ ∀ k : ℕ, 0 < k →
        worst R k ≤ C^5*(16*B) / blockFactor 2 C * s^4 * (q/r)^k := by
  obtain ⟨R,_,rest⟩ := fast_even_repeated hK hl hn hs hsq large
  exact ⟨R,rest⟩

end KeyAlternating.Fast
