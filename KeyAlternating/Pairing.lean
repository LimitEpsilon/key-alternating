import KeyAlternating.Masks

/-!
# The pairing of words and masks

The trace pairing indexes the characters of each field word.
The transpose of a permutation of the masks acts on the words.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

local notation "𝔽" => ZMod 2

variable {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [Fintype V]
    [AddCommGroup W] [Module 𝔽 W] [Fintype W]

/-- An injective assignment of masks to characters is a bijection. -/
noncomputable def dualOfInj (f : V →+ Dual 𝔽 V) (hf : Function.Injective f) :
    V ≃+ Dual 𝔽 V := by
  letI : Fintype (Dual 𝔽 V) := Fintype.ofFinite _
  exact AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hf, Fintype.card_congr (finBasis 𝔽 V).toDualEquiv.toEquiv⟩)

/-- The pairing on two words is the sum of the two pairings. -/
noncomputable def pairDual (d : V ≃+ Dual 𝔽 V) (e : W ≃+ Dual 𝔽 W) :
    (V × W) ≃+ Dual 𝔽 (V × W) :=
  dualOfInj
    { toFun := fun x => (d x.1).coprod (e x.2)
      map_zero' := by apply LinearMap.ext; intro x₀; simp
      map_add' := by intros; apply LinearMap.ext; intro x₀; simp; abel }
    (by
      intro x y h
      change (d x.1).coprod (e x.2) = (d y.1).coprod (e y.2) at h
      apply Prod.ext
      · apply d.injective
        ext v
        simpa using DFunLike.congr_fun h (v,0)
      · apply e.injective
        ext w
        simpa using DFunLike.congr_fun h (0,w))

lemma pairDual_apply (d : V ≃+ Dual 𝔽 V) (e : W ≃+ Dual 𝔽 W) (i x : V × W) :
    pairDual d e i x = d i.1 x.1 + e i.2 x.2 := rfl

/-- The transpose of the mask permutation in a symmetric pairing. -/
noncomputable def transposeMap (d : V ≃+ Dual 𝔽 V) (S : V ≃+ V) : V ≃+ V :=
  let T := LinearEquiv.ofBijective (S.toAddMonoidHom.toZModLinearMap 2) S.bijective
  (d.trans T.dualMap.toAddEquiv).trans d.symm

lemma transpose_apply (d : V ≃+ Dual 𝔽 V) (hd : ∀ i x, d i x = d x i)
    (S : V ≃+ V) (i x : V) : d i (transposeMap d S x) = d (S i) x := by
  rw [hd, hd (S i)]
  unfold transposeMap
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module 𝔽 K]
  {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)

/-- Each field word represents a character by the trace pairing. -/
noncomputable def traceMap : K →+ Dual 𝔽 K where
  toFun t := ((Gold.trForm hK 1).comp (AddMonoidHom.mulLeft t)).toZModLinearMap 2
  map_zero' := by
    ext x
    change Gold.trForm hK 1 (0*x) = 0
    simp
  map_add' t u := by
    ext x
    change Gold.trForm hK 1 ((t+u)*x) = Gold.trForm hK 1 (t*x) + Gold.trForm hK 1 (u*x)
    rw [add_mul, map_add]

/-- The trace pairing is nondegenerate. -/
noncomputable def traceDual : K ≃+ Dual 𝔽 K :=
  dualOfInj (traceMap hK) (by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have h := Even.sum_psi_mul hK hn t
    change ∑ x, chi (traceMap hK t x) = _ at h
    by_contra hne
    simp [ht, hne, chi, Fintype.card_ne_zero] at h)

lemma traceDual_apply (t x : K) : traceDual hK hn t x = Gold.trForm hK 1 (t*x) := rfl

lemma traceDual_symm (t x : K) : traceDual hK hn t x = traceDual hK hn x t := by
  rw [traceDual_apply, traceDual_apply, mul_comm]

lemma adjoint_psi (B : K ≃+ K) (t x : K) :
    Even.psi hK (t * transposeMap (traceDual hK hn) B x) = Even.psi hK (B t * x) :=
  congrArg chi (transpose_apply (traceDual hK hn) (traceDual_symm hK hn) B t x)

end KeyAlternating.Fast
