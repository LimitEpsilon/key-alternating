import KeyAlternating.DecayProfile
import KeyAlternating.EvenWindow

/-!
# The even-width theorem and comparisons

A single choice of the permutation at each width gives both comparisons.
The power-map comparison is permanent and holds for every starting pair.
The unrestricted comparison is for worst starts on a finite interval.
-/

open Filter

namespace KeyAlternating.Fast

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- Two m-bit words and a final coordinate of size one or two. -/
abbrev Blocks (m : ℕ) (I : Type) := GaloisField 2 m × GaloisField 2 m × I

lemma word_size {m : ℕ} (hm : 2 ≤ m) :
    (Fintype.card (GaloisField 2 m) : ℝ) = 2^m := by
  rw [Gold.card_galoisField (by omega)]
  push_cast
  rfl

/-- One constant works for all sufficiently large even widths and all positive steps. -/
theorem eventually_even :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (Blocks m Unit),
      IsRepeated P ∧ FastMixing P (2^m) 1 6 A ∧
      (∀ Q : Equiv.Perm (GaloisField 2 (2*m)), ∀ e : ℕ, (∀ x, Q x = x^e) →
        Contracts Q ((((2:ℝ)^m+2) / Fintype.card (GaloisField 2 (2*m)))^2) →
        ∀ a, a ≠ 0 → ∀ k : ℕ, 25 ≤ k → worst P k < tv (diffLaw Q k a) (unifNZ _)) ∧
      ∀ Q : Equiv.Perm (Blocks m Unit), Contracts Q ((((2:ℝ)^m+2)/((2:ℝ)^m)^2)^2) →
        ∀ k : ℕ, 25 ≤ k → 4*(k:ℝ) ≤ 2^m → worst P k < worst Q k := by
  let B := jointConstant 2 Unit 4 4
  let C := Update.constant B
  obtain ⟨hc,hd⟩ := joint_large 2 Unit 4 4 (by norm_num)
  refine ⟨uniformConstant 2 C (16*B),uniform_pos 2 hc _,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_large 10,
    eventually_large (threshold 2 1 C (16*B))] with m hm hs bound
  let s := Real.sqrt ((2:ℝ)^m)
  have hsq : s^2 = (2:ℝ)^m := Real.sq_sqrt (by positivity)
  have hp : 0 < s := by unfold s; positivity
  have hK := Gold.card_galoisField (n := m) (by omega)
  have hl : Fintype.card Unit = 1 := by simp
  have sz := word_size hm
  obtain ⟨P,form,one,t,rho,dist⟩ := fast_even_repeated hK hl hm hs.le (hsq.trans sz.symm) bound
  rw [sz] at t rho dist
  have hN : (Fintype.card (Blocks m Unit) : ℝ) = ((2:ℝ)^m)^2 := by
    simp only [Blocks,Fintype.card_prod,Nat.cast_mul,sz,hl,mul_one,sq]
  have hr : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m by omega)
  refine ⟨P,form,fast_profile (m := 2) (l := 1) P hc hp hsq one rho dist,?_,?_⟩
  · intro Q e he hQ a ha k hk
    exact even_large (Gold.card_galoisField (n := 2*m) (by omega)) (by omega)
      P Q hp t hc hd bound he hQ ha hk
  · intro Q hQ k hk endpt
    exact even_window P Q hN hr hp t hc hd bound hQ hk endpt

end KeyAlternating.Fast
