import KeyAlternating.FieldWidths
import KeyAlternating.RandomPerm

/-!
# Full-round comparison against a random permutation

The inputs to the two ciphers can be chosen independently. Every pair for
the fast permutation beats every pair for each minimizing competitor.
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

/-- In even dimension the comparison with every minimizing power starts at round 26. -/
theorem rounds_even :
    ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (GaloisField 2 (2*m)), poweredNorm P 1 = 1 ∧
      ∀ Q, Even.IsPowerMinimizer Q → BeatsFrom P Q 26 := by
  obtain ⟨_,_,large⟩ := field_even
  filter_upwards [large] with m h
  obtain ⟨P,mix,_,powers,_⟩ := h
  exact ⟨P,(norm_one_iff P).mpr mix.2.1,fun Q hQ =>
    beatsFrom_of_comparison P Q (j := 25) (powers Q hQ)⟩

/-- In every sufficiently large even dimension, one permutation of norm one
beats field inversion for every pair of inputs from round 26 on. -/
theorem rounds_inverse :
    ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (GaloisField 2 (2*m)), poweredNorm P 1 = 1 ∧
      BeatsFrom P (Even.invPerm _) 26 := by
  filter_upwards [rounds_even,eventually_ge_atTop 1] with m h hm
  obtain ⟨P,one,beats⟩ := h
  have hK := Gold.card_galoisField (n := 2*m) (by omega)
  exact ⟨P,one,beats _ (Even.inv_isPowerMinimizer hK hm)⟩

/-- In odd dimension the comparison with every minimizer starts at round 47. -/
theorem rounds_odd :
    ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (GaloisField 2 (2*m+1)), poweredNorm P 1 = 1 ∧
      ∀ Q, IsMinimizer Q → BeatsFrom P Q 47 := by
  obtain ⟨_,_,large⟩ := field_odd
  filter_upwards [large] with m h
  obtain ⟨P,mix,_,comp⟩ := h
  exact ⟨P,(norm_one_iff P).mpr mix.2.1,fun Q hQ =>
    beatsFrom_of_comparison P Q (j := 46) (comp Q hQ)⟩

end Fast
end KeyAlternating
