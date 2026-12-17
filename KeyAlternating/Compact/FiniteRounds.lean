import KeyAlternating.Compact.Widths
import KeyAlternating.Compact.Rounds
import KeyAlternating.Compact.Obstruction

/-!
# The first round count with vanishing worst-pair error

In even width a data-only difference obstructs two rounds. In odd width
a bit-only difference obstructs three. The all-step estimate gives matching
round counts with polynomially small pair error, for the same permutations
and for every fixed choice of word order.
-/

open Filter

namespace KeyAlternating.CompactWidths

open Fast CompactMultiplier

attribute [local instance] Fintype.ofFinite Classical.decEq

variable {m : ℕ} {rank : WordOrder m}
local notation "E" => Blocks m Unit
local notation "O" => Blocks m (ZMod 2)
local notation "r" => ((2:ℝ)^m)
local notation "Ne" => (Fintype.card E : ℝ)

theorem EvenData.lower {P : Equiv.Perm E} (data : EvenData rank P) (hm : 2 ≤ m) :
    1 - (r-1)/(Ne-1) ≤ worst P 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := data
  simp only [worst,diffLaw_hybrid]
  rw [← word_size hm]
  exact repeated_worst_one_sharp _ _ _ _ _ _

theorem OddData.lower {P : Equiv.Perm O} (data : OddData rank P) (hm : 2 ≤ m) :
    1 - (r^2/2)/(2*r^2-1) ≤ worst P 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := data
  rw [← word_size hm]
  exact odd_worst_two _ _ _ _ _ _ (ZMod.card 2)

/-- The same public permutation realizes the finite-round upper and lower
bounds. The error is measured against an actual uniform random permutation. -/
theorem finite_rounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ order : WordOrder m,
      (∃ P : Equiv.Perm (Blocks m Unit), EvenData order P ∧
        1 - ((2:ℝ)^m-1)/((Fintype.card (Blocks m Unit):ℝ)-1) ≤ worst P 1 ∧
        ∀ x y, x ≠ y →
          pairError P 3 x y ≤ 2*C^3/(Fintype.card (Blocks m Unit):ℝ)^((1:ℝ)/12) ∧
          pairError P 4 x y ≤ 2*C^4/(Fintype.card (Blocks m Unit):ℝ)^((5:ℝ)/8)) ∧
      (∃ P : Equiv.Perm (Blocks m (ZMod 2)), OddData order P ∧
        1 - (((2:ℝ)^m)^2/2)/(2*((2:ℝ)^m)^2-1) ≤ worst P 2 ∧
        ∀ x y, x ≠ y →
          pairError P 4 x y ≤ 2*C^4/(Fintype.card (Blocks m (ZMod 2)):ℝ)^((1:ℝ)/3)) := by
  obtain ⟨C,hC,both⟩ := eventually_both
  refine ⟨C,hC,?_⟩
  filter_upwards [both,eventually_ge_atTop 2] with k h hk order
  obtain ⟨⟨P,p,hp⟩,⟨Q,q,hq⟩⟩ := h order
  have hsize := word_size hk
  have hr : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have even : (Fintype.card (Blocks k Unit):ℝ) ≤ 2*((2:ℝ)^k)^2 := by
    simp only [Blocks,Fintype.card_prod,Nat.cast_mul,hsize,Fintype.card_unit,mul_one]
    nlinarith
  have odd : (Fintype.card (Blocks k (ZMod 2)):ℝ) ≤ 2*((2:ℝ)^k)^2 := by
    simp only [Blocks,Fintype.card_prod,Nat.cast_mul,hsize,ZMod.card,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  exact ⟨⟨P,p,p.lower hk,fun _ _ ne =>
    ⟨hp.three_rounds_even hC hr even ne,hp.four_rounds_even hC hr even ne⟩⟩,
    ⟨Q,q,q.lower hk,fun _ _ ne => hq.four_rounds_odd hC hr odd ne⟩⟩

end KeyAlternating.CompactWidths
