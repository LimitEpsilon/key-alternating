import KeyAlternating.EvenWidths
import KeyAlternating.FastOdd

/-!
# The odd-width theorem and comparison

The two word coordinates have m bits each. The final bit brings the
dimension to 2m+1. The threshold and constant are independent of m.
-/

open Filter

namespace KeyAlternating.Fast

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- One constant works for all sufficiently large odd widths and all positive steps. -/
theorem eventually_odd :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (Blocks m (ZMod 2)),
      IsRepeated P ∧ FastMixing P (2^m) 2 9 A ∧
      ∀ Q : Equiv.Perm (Blocks m (ZMod 2)), Star Q →
        ∀ a, a ≠ 0 → ∀ k : ℕ, 46 ≤ k → worst P k < tv (diffLaw Q k a) (unifNZ _) := by
  let B := jointConstant 6 (ZMod 2) (10^14) 32
  let C := Update.constant B
  have hc : 1 ≤ C := (joint_large 6 (ZMod 2) (10^14) 32 (by norm_num)).1
  refine ⟨uniformConstant 5 C (16*B),uniform_pos 5 hc _,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_large (10^18),
    eventually_large (threshold 5 2 C (16*B))] with m hm hs bound
  let s := Real.sqrt ((2:ℝ)^m)
  have hsq : s^2 = (2:ℝ)^m := Real.sq_sqrt (by positivity)
  have hp : 0 < s := by unfold s; positivity
  have hK := Gold.card_galoisField (n := m) (by omega)
  have sz := word_size hm
  have hn : m ≠ 0 := by omega
  have hsize := hsq.trans sz.symm
  obtain ⟨d,F,g,e,bit,he,hb,sites,t⟩ := odd_tags hK (ZMod.card 2) hn hs hsize
  have big : s+32 < (Fintype.card (GaloisField 2 m):ℝ)-4 := by
    change 10^18 < s at hs
    nlinarith only [hs,hsize]
  have h1 : 1 ≤ s := by change 10^18 < s at hs; linarith only [hs]
  obtain ⟨P,form,one,track⟩ := construct_odd_repeated hK hn d F g e bit he
    (ZMod.card 2) hb hm h1 hsize (by norm_num : (1:ℝ) ≤ 32) big sites t
  rw [sz] at track
  have scale : (Fintype.card (Blocks m (ZMod 2)):ℝ) = 2*((2:ℝ)^m)^2 := by
    simp only [Blocks, Fintype.card_prod, Nat.cast_mul, sz, ZMod.card, Nat.cast_ofNat]
    ring
  have hr : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m by omega)
  have hd : 0 < 16*B := (joint_large 6 (ZMod 2) (10^14) 32 (by norm_num)).2
  obtain ⟨rho,dist,comp⟩ := odd_conclusion P scale hr hp track hc hd bound
  exact ⟨P,form,fast_profile (m := 5) (l := 2) P hc hp hsq one rho dist,comp⟩

end KeyAlternating.Fast
