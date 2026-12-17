import KeyAlternating.DecayProfile
import KeyAlternating.Compact.FastSwitchedEven
import KeyAlternating.Compact.FastSwitchedOdd

/-!
# Compact permutations at every sufficiently large width

Fix the ordering of the words before choosing the parameters. The storage
witnesses record the three coefficients of the data map, the field constants
and a bounded number of signed cutoffs. The same constant can be used in
the rate and distance estimates for both parities.
-/

open Filter Module

namespace KeyAlternating.Fast

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- Two m-bit words and a final coordinate of size one or two. -/
abbrev Blocks (m : ℕ) (I : Type) := GaloisField 2 m × GaloisField 2 m × I

lemma word_size {m : ℕ} (hm : 2 ≤ m) :
    (Fintype.card (GaloisField 2 m) : ℝ) = 2^m := by
  rw [Gold.card_galoisField (by omega)]
  push_cast
  rfl

end KeyAlternating.Fast

namespace KeyAlternating.CompactWidths

open Fast CompactMultiplier CompactOdd

attribute [local instance] Fintype.ofFinite Classical.decEq

local notation "K" => GaloisField 2

/-- The ambient encoding of words is arbitrary and independent of the parameters. -/
abbrev WordOrder (m : ℕ) := K m ≃ Fin (Fintype.card (K m))

/-- The physical data map is determined by three field elements. -/
def ThreeCoefficients {m : ℕ} (A : K m ≃+ K m) : Prop :=
  ∃ b₀ b₁ b₂ : K m, ∀ x, A x = b₀*x + (b₁*x)^(2^(m-1)) + (b₂*x)^(2^(m-2))

/-- The mask for the last bit is fixed once and for all. -/
noncomputable def binaryDual : ZMod 2 ≃+ Dual (ZMod 2) (ZMod 2) :=
  (Module.finBasis (ZMod 2) (ZMod 2)).toDualEquiv.toAddEquiv

/-- Even widths use one signed cutoff and six field elements. -/
def EvenData {m : ℕ} (rank : WordOrder m) (P : Equiv.Perm (Blocks m Unit)) : Prop :=
  ∃ (hm : m ≠ 0) (e : K m) (he : e ≠ 0) (ht : Gold.tr m e = 1) (cut : SwitchCut (K m))
    (A : K m ≃+ K m) (a : K m) (ha : a ≠ 0) (k : K m),
    let hK := Gold.card_galoisField hm
    let S := orbitSwitch rank (phase hK (e^2) id) cut
    ThreeCoefficients A ∧ P = repeated (conjTag S he) (fun _ => 0) A ha (A k) (evenOrder hK hm ht)

/-- Odd widths add one field element and eight signed bit cutoffs. -/
def OddData {m : ℕ} (rank : WordOrder m) (P : Equiv.Perm (Blocks m (ZMod 2))) : Prop :=
  ∃ (hm : m ≠ 0) (e γ : K m) (he : e ≠ 0) (ht : Gold.tr m e = 1)
    (cut : SwitchCut (K m)) (c : Cuts (K m)) (A : K m ≃+ K m) (a : K m) (ha : a ≠ 0) (k : K m),
    let hK := Gold.card_galoisField hm
    let S := orbitSwitch rank (phase hK (e^2) id) cut
    let g := bitRule hK rank (conjSign hK e S) (1 : ZMod 2) (conjInput S he) γ c
    γ ≠ 0 ∧ Gold.tr m γ = 0 ∧ ThreeCoefficients A ∧
      P = repeated (conjTag S he) g A ha (A k) (oddOrder hK hm binaryDual e 1 (trace_one hK hm ht))

/-- A uniform bound for all sufficiently large blocks of width `2m`. -/
theorem eventually_even :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ rank : WordOrder m,
      ∃ P : Equiv.Perm (Blocks m Unit), EvenData rank P ∧ FastMixing P (2^m) 1 6 C := by
  let B := jointConstant 2 Unit 20 4
  let C := Update.constant B
  have hc : 1 ≤ C := (joint_large 2 Unit 20 4 (by norm_num)).1
  refine ⟨uniformConstant 2 C (16*B),uniform_pos 2 hc _,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_large 100,
    eventually_large (threshold 2 1 C (16*B))] with m hm hs bound rank
  have hn : m ≠ 0 := by omega
  have sz := word_size hm
  have hsq := (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^m)).trans sz.symm
  obtain ⟨e,he,cut,ht,A,a,ha,k,hA,_,_,mix⟩ :=
    even_orbit (Gold.card_galoisField hn) hm rank hs.le hsq bound
  rw [sz] at mix
  exact ⟨_,⟨hn,e,he,ht,cut,A,a,ha,k,hA.formula hm,rfl⟩,mix⟩

private lemma odd_at_width {m : ℕ} (hm : 2 ≤ m) (hn : m ≠ 0) (rank : WordOrder m)
    {s : ℝ} (hs : 10^9 ≤ s) (hsq : s^2 = Fintype.card (K m))
    (bound : let B := jointConstant 6 (ZMod 2) 2000020 32
             threshold 5 2 (Update.constant B) (16*B) < s) :
    let B := jointConstant 6 (ZMod 2) 2000020 32
    let C := uniformConstant 5 (Update.constant B) (16*B)
    ∃ P : Equiv.Perm (Blocks m (ZMod 2)),
      OddData rank P ∧ FastMixing P (Fintype.card (K m)) 2 9 C := by
  obtain ⟨e,γ,he,ht,cut,c,hγ,htr,A,a,ha,k,hA,_,_,mix⟩ := fast_switched_odd
    (Gold.card_galoisField hn) hn rank binaryDual 1 hm (ZMod.card 2) one_ne_zero hs hsq bound
  refine ⟨_,?_,mix⟩
  exact ⟨hn,e,γ,he,ht,cut,c,A,a,ha,k,hγ,htr,hA.formula hm,rfl⟩

/-- A uniform bound for all sufficiently large blocks of width `2m+1`. -/
theorem eventually_odd :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ rank : WordOrder m,
      ∃ P : Equiv.Perm (Blocks m (ZMod 2)), OddData rank P ∧ FastMixing P (2^m) 2 9 C := by
  let B := jointConstant 6 (ZMod 2) 2000020 32
  let C := Update.constant B
  have hc : 1 ≤ C := (joint_large 6 (ZMod 2) 2000020 32 (by norm_num)).1
  refine ⟨uniformConstant 5 C (16*B),uniform_pos 5 hc _,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_large (10^9),
    eventually_large (threshold 5 2 C (16*B))] with m hm hs bound rank
  have hn : m ≠ 0 := by omega
  have sz := word_size hm
  have hsq := (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^m)).trans sz.symm
  rw [← sz]
  exact odd_at_width hm hn rank hs.le hsq bound

private lemma enlarge {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {P : Equiv.Perm V} {r C D : ℝ} {l d : ℕ} (hr : 0 < r) (hc : 0 < C) (le : C ≤ D)
    (h : FastMixing P r l d C) : FastMixing P r l d D := by
  have hd := hc.trans_le le
  have step := div_le_div_of_nonneg_right le (by positivity : 0 ≤ r^(1+(2*(d:ℝ))⁻¹))
  exact ⟨h.1,h.2.1,h.2.2.1.trans step,fun k hk => (h.2.2.2 k hk).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right le (by positivity))
      (pow_le_pow_left₀ (by positivity) step k) (by positivity) (by positivity))⟩

/-- One constant and one threshold work for both parities and every fixed ordering. -/
theorem eventually_both :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ rank : WordOrder m,
      (∃ P : Equiv.Perm (Blocks m Unit), EvenData rank P ∧ FastMixing P (2^m) 1 6 C) ∧
      (∃ P : Equiv.Perm (Blocks m (ZMod 2)), OddData rank P ∧ FastMixing P (2^m) 2 9 C) := by
  obtain ⟨C,hC,ev⟩ := eventually_even
  obtain ⟨D,hD,od⟩ := eventually_odd
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ev,od] with m he ho rank
  obtain ⟨P,p,hp⟩ := he rank
  obtain ⟨Q,q,hq⟩ := ho rank
  exact ⟨⟨P,p,enlarge (by positivity) hC (le_max_left _ _) hp⟩,
    ⟨Q,q,enlarge (by positivity) hD (le_max_right _ _) hq⟩⟩

end KeyAlternating.CompactWidths
