import KeyAlternating.OddWidths
import KeyAlternating.Relabel
import KeyAlternating.Minimizers

/-!
# The comparisons on a common field of blocks

A single permutation works at each width. Minimization is expressed by
comparison with every competitor in the relevant class. No contraction
hypothesis on a minimizer is needed.
-/

open Filter

namespace KeyAlternating.Fast

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

lemma FastMixing.relabel {P : Equiv.Perm V} {Q : Equiv.Perm W} {r A : ℝ} {l d : ℕ}
    (h : FastMixing P r l d A) (f : Relabel P Q) : FastMixing Q r l d A := by
  refine ⟨contracts_one _,(norm_one_iff _).mp ?_,f.rate_eq.le.trans h.2.2.1,fun k hk => ?_⟩
  · exact (f.norm_eq 1).trans ((norm_one_iff _).mpr h.2.1)
  · exact (f.worst_eq k).le.trans (h.2.2.2 k hk)

attribute [local instance] Fintype.ofFinite Classical.decEq

local notation "K" => GaloisField 2

/-- Permanent comparison against all minimizing powers. For the unrestricted
minimum the comparison holds through a quarter of the word count. -/
theorem field_even :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (K (2*m)),
      FastMixing P (2^m) 1 6 A ∧ 1-1/(2:ℝ)^m ≤ worst P 1 ∧
      (∀ Q : Equiv.Perm (K (2*m)), Even.IsPowerMinimizer Q →
        ∀ a, a ≠ 0 → ∀ k : ℕ, 25 ≤ k → worst P k < tv (diffLaw Q k a) (unifNZ _)) ∧
      ∀ Q : Equiv.Perm (K (2*m)), IsMinimizer Q →
        ∀ k : ℕ, 25 ≤ k → 4*(k:ℝ) ≤ 2^m → worst P k < worst Q k := by
  obtain ⟨A,hA,large⟩ := eventually_even
  refine ⟨A,hA,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with m h hm
  obtain ⟨R,form,mix,powers,window⟩ := h
  have hK := Gold.card_galoisField (n := 2*m) (by omega)
  have size : Fintype.card (Blocks m Unit) = Fintype.card (K (2*m)) := by
    rw [hK]
    simp [Blocks,Gold.card_galoisField (n := m) (by omega),two_mul,pow_add]
  obtain ⟨P,⟨f⟩⟩ := Relabel.exists_perm R size
  refine ⟨P,mix.relabel f,?_,?_,?_⟩
  · rw [f.worst_eq,← word_size hm]
    exact form.worst_one
  · intro Q best a ha k hk
    have opt := (Even.power_minimum hK (by omega) Q best).1
    obtain ⟨d,hd⟩ := best.1
    rw [f.worst_eq]
    exact powers Q d hd ((poweredNorm_one _).mp opt.le).2 a ha k hk
  · intro Q best k hk endpt
    obtain ⟨S,⟨g⟩⟩ := Relabel.exists_perm Q size.symm
    have upper := (best (Even.invPerm _)).trans ((poweredNorm_one _).mpr
      ⟨by positivity,Even.inv_contracts hK (by omega)⟩)
    have count : (Fintype.card (K (2*m)):ℝ) = ((2:ℝ)^m)^2 := by
      rw [hK,pow_mul']; push_cast; rfl
    rw [count,← g.norm_eq] at upper
    rw [f.worst_eq,← g.worst_eq]
    exact window S ((poweredNorm_one _).mp upper).2 k hk endpt

/-- Permanent comparison with every start of every one-step minimizer in odd dimension. -/
theorem field_odd :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∃ P : Equiv.Perm (K (2*m+1)),
      FastMixing P (2^m) 2 9 A ∧ 1-1/(2:ℝ)^m ≤ worst P 1 ∧
      ∀ Q : Equiv.Perm (K (2*m+1)), IsMinimizer Q →
        ∀ a, a ≠ 0 → ∀ k : ℕ, 46 ≤ k → worst P k < tv (diffLaw Q k a) (unifNZ _) := by
  obtain ⟨A,hA,large⟩ := eventually_odd
  refine ⟨A,hA,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with m h hm
  obtain ⟨R,form,mix,comp⟩ := h
  have hK := Gold.card_galoisField (n := 2*m+1) (by omega)
  have hn : 3 ≤ Fintype.card (K (2*m+1)) := by
    rw [hK]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have size : Fintype.card (Blocks m (ZMod 2)) = Fintype.card (K (2*m+1)) := by
    rw [hK]
    simp [Blocks,Gold.card_galoisField (n := m) (by omega),ZMod.card,two_mul,pow_add,mul_assoc]
  obtain ⟨P,⟨f⟩⟩ := Relabel.exists_perm R size
  refine ⟨P,mix.relabel f,?_,?_⟩
  · rw [f.worst_eq,← word_size hm]
    exact form.worst_one
  · intro Q best a ha k hk
    have star := (minimizer_iff_star hK ⟨m,rfl⟩ hn Q).mp best
    obtain ⟨S,⟨g⟩⟩ := Relabel.exists_perm Q size.symm
    have hS : Star S := by
      rw [← norm_eq_iff_star S (by omega),g.norm_eq,size]
      exact (norm_eq_iff_star Q hn).mpr star
    rw [f.worst_eq,← g.tv_eq]
    exact comp S hS _ ((map_ne_zero_iff g.e g.e.injective).mpr ha) k hk

end KeyAlternating.Fast
