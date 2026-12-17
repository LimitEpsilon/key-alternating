import KeyAlternating.Compact.Widths
import KeyAlternating.SixBlocks
import KeyAlternating.Relabel
import KeyAlternating.Minimizers

/-!
# Full-round comparison against a random permutation

The same permutation works for every competitor above the spectral threshold.
For a power permutation the distance is independent of the nonzero input difference.
-/

open Filter

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The statistical distance in the pair experiment with independent uniform round keys. -/
noncomputable def pairError (P : Equiv.Perm V) (r : ℕ) (x y : V) : ℝ :=
  tv (law fun keys : Fin r → V => (cipher P r keys x,cipher P r keys y))
    (law fun π : Equiv.Perm V => (π x,π y))

/-- Round k+1 gives the statistical distance after k difference steps. -/
theorem pairError_eq (P : Equiv.Perm V) (k : ℕ) {x y : V} (h : x ≠ y) :
    pairError P (k+1) x y = tv (diffLaw P k (y-x)) (unifNZ V) := by
  rw [pairError,law_randomPerm_pair h,tv_pair_eq]

/-- The first permutation wins for every choice of the two input pairs from round r₀ on. -/
def BeatsFrom (P Q : Equiv.Perm V) (r₀ : ℕ) : Prop :=
  ∀ r : ℕ, r₀ ≤ r → ∀ x y u v : V, x ≠ y → u ≠ v → pairError P r x y < pairError Q r u v

lemma beatsFrom_of_comparison (P Q : Equiv.Perm V) {j : ℕ}
    (cmp : ∀ a, a ≠ 0 → ∀ k : ℕ, j ≤ k → worst P k < tv (diffLaw Q k a) (unifNZ V)) :
    BeatsFrom P Q (j+1) := by
  rintro (_|k) hk x y u v hxy huv
  · omega
  rw [pairError_eq _ _ hxy,pairError_eq _ _ huv]
  exact (tv_le_worst P k (sub_ne_zero.mpr hxy.symm)).trans_lt
    (cmp _ (sub_ne_zero.mpr huv.symm) k (by omega))

namespace Fast

attribute [local instance] Fintype.ofFinite Classical.decEq

open CompactWidths

local notation "K" => GaloisField 2

/-- The early strict comparison and the six-block bound use the same permutation. -/
def Comparison (P : Equiv.Perm V) (r : ℝ) (l d : ℕ) : Prop :=
  ∀ Q : Equiv.Perm V, 1/Real.sqrt (Fintype.card V) ≤ rate Q →
    (∀ k : ℕ, 1+(l+3)*d ≤ k → worst P k < worst Q k) ∧
    (∀ k : ℕ, 1+6*d ≤ k → Real.sqrt r * worst P k ≤ worst Q k)

private lemma compare_large {l d : ℕ} {A : ℝ} (ha : 0 < A) (hd : 1 ≤ d) (hl : l ≤ 2) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
      [Fintype W] [DecidableEq W] {P : Equiv.Perm W}, FastMixing P (2^m) l d A →
      (Fintype.card W : ℝ) ≤ 2*((2:ℝ)^m)^2 → Comparison P (2^m) l d := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [t.eventually (after_blocks (l := l) 0 (l+3) ha hd (by omega)),
    t.eventually (six_blocks ha hd hl)] with m early six W _ _ _ _ P mix size Q slow
  exact ⟨fun k hk => by simpa using early mix size Q slow k hk, six mix size Q slow⟩

private lemma transport [Module (ZMod 2) V] {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] {P : Equiv.Perm W} {r A : ℝ} {l d : ℕ}
    (mix : FastMixing P r l d A) (size : Fintype.card W = Fintype.card V) :
    ∃ Q : Equiv.Perm V, Nonempty (Relabel P Q) ∧ FastMixing Q r l d A := by
  obtain ⟨Q,⟨f⟩⟩ := Relabel.exists_perm P size
  refine ⟨Q,⟨f⟩,contracts_one _,(norm_one_iff _).mp ?_,f.rate_eq.le.trans mix.2.2.1,fun k hk => ?_⟩
  · exact (f.norm_eq 1).trans ((norm_one_iff _).mpr mix.2.1)
  · exact (f.worst_eq k).le.trans (mix.2.2.2 k hk)

/-- The rate bound and the uniform comparison hold together at every sufficiently large width. -/
theorem uniform_comparison :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ rank : WordOrder m,
      (∃ P : Equiv.Perm (K (2*m)), FastMixing P (2^m) 1 6 A ∧ Comparison P (2^m) 1 6 ∧
        ∃ R, EvenData rank R ∧ Nonempty (Relabel R P)) ∧
      (∃ P : Equiv.Perm (K (2*m+1)), FastMixing P (2^m) 2 9 A ∧ Comparison P (2^m) 2 9 ∧
        ∃ R, OddData rank R ∧ Nonempty (Relabel R P)) := by
  obtain ⟨A,hA,constr⟩ := eventually_both
  refine ⟨A,hA,?_⟩
  filter_upwards [constr,eventually_ge_atTop 2,
    compare_large (l := 1) (d := 6) hA (by decide) (by decide),
    compare_large (l := 2) (d := 9) hA (by decide) (by decide)] with m h hm ev od rank
  obtain ⟨⟨P,p,hp⟩,⟨Q,q,hq⟩⟩ := h rank
  have sz := Gold.card_galoisField (n := m) (by omega)
  have he := Gold.card_galoisField (n := 2*m) (by omega)
  have ho := Gold.card_galoisField (n := 2*m+1) (by omega)
  constructor
  · have eq : Fintype.card (Blocks m Unit) = Fintype.card (K (2*m)) := by
      rw [he]
      simp [Blocks,sz,two_mul,pow_add]
    obtain ⟨R,f,mix⟩ := transport hp eq
    refine ⟨R,mix,ev mix ?_,P,p,f⟩
    rw [he,pow_mul']
    push_cast
    nlinarith [sq_nonneg ((2:ℝ)^m)]
  · have eq : Fintype.card (Blocks m (ZMod 2)) = Fintype.card (K (2*m+1)) := by
      rw [ho]
      simp [Blocks,sz,two_mul,pow_add,ZMod.card,mul_assoc]
    obtain ⟨R,f,mix⟩ := transport hq eq
    refine ⟨R,mix,od mix ?_,Q,q,f⟩
    rw [ho,pow_succ,pow_mul']
    push_cast
    exact le_of_eq (mul_comm _ _)

/-- For a minimizing power every pair has the same error as the worst pair. -/
theorem rounds_even :
    ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (K (2*m)), poweredNorm P 1 = 1 ∧
      ∀ Q, Even.IsPowerMinimizer Q → BeatsFrom P Q 26 := by
  obtain ⟨_,_,large⟩ := uniform_comparison
  filter_upwards [large,eventually_ge_atTop 1] with m h hm
  obtain ⟨P,mix,cmp,_⟩ := (h (Fintype.equivFin _)).1
  have hK := Gold.card_galoisField (n := 2*m) (by omega)
  have hN : 3 ≤ Fintype.card (K (2*m)) := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨P,(norm_one_iff P).mpr mix.2.1,fun Q best => beatsFrom_of_comparison P Q (j := 25) ?_⟩
  obtain ⟨v,hv⟩ := best.1
  obtain ⟨norm,rateEq,_⟩ := Even.power_minimum hK hm Q best
  intro a ha k hk
  refine ((cmp Q ((norm_lower Q hN).trans_eq (norm.trans rateEq.symm))).1 k hk).trans_le ?_
  apply worst_le Q k (tv_nonneg _ _)
  intro b hb
  rw [Even.power_tv Q hv ha,Even.power_tv Q hv hb]

/-- In every sufficiently large even dimension, one permutation of norm one
beats field inversion for every pair of inputs from round 26 on. -/
theorem rounds_inverse :
    ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (GaloisField 2 (2*m)), poweredNorm P 1 = 1 ∧
      BeatsFrom P (Even.invPerm _) 26 := by
  filter_upwards [rounds_even,eventually_ge_atTop 1] with m h hm
  obtain ⟨P,one,beats⟩ := h
  have hK := Gold.card_galoisField (n := 2*m) (by omega)
  exact ⟨P,one,beats _ (Even.inv_isPowerMinimizer hK hm)⟩

end Fast
end KeyAlternating
