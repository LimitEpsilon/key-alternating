import KeyAlternating.ToTargets
import KeyAlternating.OddConstruction

/-!
# Fast mixing in odd dimension

The sign construction supplies all the data for the recurrence.
One threshold on the word size gives the comparison at every step from 46.
-/

open Module
namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (hl : Fintype.card I = 2) {s : ℝ}
local notation "r" => (Fintype.card K : ℝ)

include hl hK in
theorem odd_tags (hn : n ≠ 0) (hs : 10^18 < s) (hsq : s^2 = r) :
    ∃ (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I) (e : K) (bit : I),
      traceDual hK hn e e = 1 ∧ bit ≠ 0 ∧ Changes hK d F g s (10^14) ∧
      OddTargets hK d F g e bit s 32 := by
  obtain ⟨e,he⟩ := Even.exists_tr_eq_one hK hn
  have hnz : e ≠ 0 := by intro h; simp [h,Gold.tr_zero] at he
  obtain ⟨A,S,a,γ,ha,hγ,hS,same,ready⟩ := Tag.odd_signs hK hn hnz hs hsq
  let d := (Module.finBasis (ZMod 2) I).toDualEquiv.toAddEquiv
  obtain ⟨_,bit,flip⟩ := bit_choice hl.le d
  obtain ⟨hb,all⟩ := bit_cases bit hl flip
  obtain ⟨g,hg⟩ := sign_bit d A hb
  refine ⟨d,A.F,g,e,bit,?_,hb,⟨S,a,γ,ha,hγ,hS,?_⟩,ready.targets hK d g hg⟩
  · simp [traceDual_apply,Gold.trForm,← sq,Gold.tr_sq hK,he]
  · intro b x hx
    refine ⟨(same x hx).1,fun h => ?_⟩
    rw [(all b).resolve_left h]
    exact (hg x).trans (same x hx).2

include hl hK in
/-- This permutation has one-step norm one and beats every minimizer from step 46. -/
theorem fast_odd (hn : 2 ≤ n) (hs : 10^18 < s) (hsq : s^2 = r)
    (bound : let B := jointConstant 6 I (10^14) 32
             threshold 5 2 (Update.constant B) (16*B) < s) :
    let B := jointConstant 6 I (10^14) 32
    let C := Update.constant B
    let q := stepFactor 5 C s
    ∃ R : Equiv.Perm (K × K × I), (∀ c, Contracts R c → 1 ≤ c) ∧
      rate R ≤ q/r ∧ (∀ k : ℕ, 0 < k →
        worst R k ≤ C^8*(16*B) / blockFactor 5 C * s^5 * (q/r)^k) ∧
      ∀ Q : Equiv.Perm (K × K × I), Star Q → ∀ a, a ≠ 0 → ∀ k : ℕ, 46 ≤ k →
        worst R k < tv (diffLaw Q k a) (unifNZ (K × K × I)) := by
  have hn' : n ≠ 0 := by omega
  obtain ⟨d,F,g,e,bit,he,hb,sites,t⟩ := odd_tags hK hl hn' hs hsq
  have large : s+32 < r-4 := by nlinarith only [hs,hsq]
  exact fast_odd_of_targets hK hn' d F g e bit he hl hb hn (by linarith only [hs])
    hsq (by norm_num) large sites t bound

end KeyAlternating.Fast
