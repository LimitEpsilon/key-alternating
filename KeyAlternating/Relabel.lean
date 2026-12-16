import KeyAlternating.NormRate

/-!
# Changing binary coordinates

The block presentation and the single-field presentation need not be
definitionally equal. An additive change of coordinates preserves each
starting distance, every powered norm and the spectral radius.
-/

open Finset Filter

namespace KeyAlternating

variable {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- A conjugacy of permutations by an additive equivalence. -/
structure Relabel (P : Equiv.Perm V) (Q : Equiv.Perm W) where
  e : V ≃+ W
  comm : ∀ x, Q (e x) = e (P x)

namespace Relabel

variable {P : Equiv.Perm V} {Q : Equiv.Perm W} (f : Relabel P Q)

/-- Use the inverse change of coordinates. -/
def symm : Relabel Q P where
  e := f.e.symm
  comm y := by obtain ⟨x,rfl⟩ := f.e.surjective y; simp [f.comm]

include f

/-- The kernel is unchanged when both differences are relabeled. -/
theorem kernel_eq (a b : V) : kernel Q (f.e a) (f.e b) = kernel P a b := by
  unfold kernel law
  rw [← Equiv.sum_comp f.e.toEquiv, Fintype.card_congr f.e.toEquiv]
  simp [← map_add,f.comm,← map_sub]

/-- The change of coordinates commutes with every step of the difference chain. -/
theorem law_eq (k : ℕ) (a b : V) : diffLaw Q k (f.e a) (f.e b) = diffLaw P k a b := by
  induction k generalizing b with
  | zero => simp [diffLaw]
  | succ k ih =>
    rw [diffLaw,diffLaw,← Equiv.sum_comp f.e.toEquiv]
    change (∑ x, diffLaw Q k (f.e a) (f.e x) * kernel Q (f.e x) (f.e b)) = _
    simp only [ih,f.kernel_eq]

/-- Corresponding starting differences give equal statistical distances. -/
theorem tv_eq (k : ℕ) (a : V) :
    tv (diffLaw Q k (f.e a)) (unifNZ W) = tv (diffLaw P k a) (unifNZ V) := by
  unfold tv
  rw [← Equiv.sum_comp f.e.toEquiv]
  simp [f.law_eq,unifNZ,Fintype.card_congr f.e.toEquiv]

lemma worst_le (k : ℕ) : worst P k ≤ worst Q k := by
  apply KeyAlternating.worst_le _ _ (NNReal.coe_nonneg _)
  intro a ha
  rw [← f.tv_eq]
  exact tv_le_worst _ _ ((map_ne_zero_iff f.e f.e.injective).mpr ha)

/-- Changing coordinates preserves the worst error. -/
theorem worst_eq (k : ℕ) : worst Q k = worst P k :=
  le_antisymm (f.symm.worst_le k) (f.worst_le k)

lemma contractsAt {k : ℕ} {c : ℝ} (h : ContractsAt P k c) : ContractsAt Q k c := by
  intro x hz hs
  have bound := h (x ∘ f.e) (by simp [hz]) ((Equiv.sum_comp f.e.toEquiv x).trans hs)
  rw [← Equiv.sum_comp f.e.toEquiv,← Equiv.sum_comp f.e.toEquiv (fun a => x a ^ 2)]
  have step (b : V) : ∑ a, x a * diffLaw Q k a (f.e b) =
      ∑ a, x (f.e a) * diffLaw P k a b := by
    rw [← Equiv.sum_comp f.e.toEquiv]
    exact sum_congr rfl (fun a _ => congrArg (x (f.e a) * ·) (f.law_eq k a b))
  change (∑ b, (∑ a, x a * diffLaw Q k a (f.e b))^2) ≤ c * ∑ a, x (f.e a)^2
  simp_rw [step]
  exact bound

/-- Changing coordinates preserves every powered norm. -/
theorem norm_eq (k : ℕ) : poweredNorm Q k = poweredNorm P k := by
  obtain ⟨hp,cp⟩ := poweredNorm_spec P k
  obtain ⟨hq,cq⟩ := poweredNorm_spec Q k
  exact le_antisymm ((poweredNorm_le_iff Q k).mpr ⟨hp,f.contractsAt cp⟩)
    ((poweredNorm_le_iff P k).mpr ⟨hq,f.symm.contractsAt cq⟩)

variable [Module (ZMod 2) V] [Module (ZMod 2) W]

/-- The equal worst errors have the same limiting root. -/
theorem rate_eq : rate Q = rate P :=
  tendsto_nhds_unique (worst_root_tendsto Q) (by simpa only [f.worst_eq] using worst_root_tendsto P)

omit f [DecidableEq V] [DecidableEq W] in
/-- Binary spaces of the same cardinality support the same permutations up to relabeling. -/
theorem exists_perm (P : Equiv.Perm V) (size : Fintype.card V = Fintype.card W) :
    ∃ Q : Equiv.Perm W, Nonempty (Relabel P Q) := by
  have dim : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := W),ZMod.card] at size
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) size
  let e := (LinearEquiv.ofFinrankEq _ _ dim).toAddEquiv
  exact ⟨(e.symm.toEquiv.trans P).trans e.toEquiv,⟨⟨e,fun x => by simp⟩⟩⟩

end Relabel
end KeyAlternating
