import KeyAlternating.Compact.SharedGaps

/-!
# Switching the coordinates of inversion

Conjugating inversion by a change of coordinates that preserves translation
by one leaves both normalized partners unchanged.
-/

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] (S : Equiv.Perm K) {e : K}

/-- Convert a normalized word into an input tag. -/
def conjInput (he : e ≠ 0) : Equiv.Perm K := S.trans (Equiv.mulLeft₀ e he)

/-- Invert in normalized coordinates, using the same coordinates on the output. -/
def conjTag (he : e ≠ 0) : Equiv.Perm K :=
  (conjInput S he).symm.trans ((Equiv.inv K).trans (conjInput S he))

theorem conjInput_apply (he : e ≠ 0) (z : K) : conjInput S he z = e*S z := rfl

theorem conjTag_apply (he : e ≠ 0) (z : K) :
    conjTag S he (conjInput S he z) = conjInput S he z⁻¹ := by
  simp [conjTag]

/-- Without a switch the tag is precisely the original scaled inverse. -/
theorem conjTag_refl (he : e ≠ 0) :
    conjTag (Equiv.refl K) he = scaledInv (pow_ne_zero 2 he) := by
  ext x
  obtain ⟨z,rfl⟩ := (conjInput (Equiv.refl K) he).surjective x
  rw [conjTag_apply]
  exact (scaled_apply he z).symm

theorem conjTag_symm (he : e ≠ 0) : (conjTag S he).symm = conjTag S he := by
  ext x
  obtain ⟨z,rfl⟩ := (conjInput S he).surjective x
  apply (conjTag S he).injective
  rw [Equiv.apply_symm_apply, conjTag_apply, conjTag_apply, inv_inv]

theorem conjInput_shift (he : e ≠ 0) (shift : ∀ z, S (z+1) = S z + 1) (z : K) :
    conjInput S he (z+1) = conjInput S he z + e := by
  rw [conjInput_apply, conjInput_apply, shift, mul_add, mul_one]

variable [CharP K 2]

/-- Both words have gap `e` just when the two normalized partners coincide. -/
theorem conj_gap_iff (he : e ≠ 0) (shift : ∀ z, S (z+1) = S z + 1) (z : K) :
    conjTag S he (conjInput S he z) + conjTag S he (conjInput S he z + e) = e ↔
      z+1 = partner K z := by
  have eq (a b : K) : a+b = e ↔ b = a+e := by
    rw [add_comm a, ← CharTwo.sub_eq_add b a, sub_eq_iff_eq_add, add_comm e]
  rw [← conjInput_shift S he shift, conjTag_apply, conjTag_apply, eq,
    ← conjInput_shift S he shift, Equiv.apply_eq_iff_eq, inv_eq_iff_eq_inv, partner_apply]

variable [Fintype K] [DecidableEq K] {n : ℕ} (hK : Fintype.card K = 2^n)

/-- The original trace character pulled back to normalized coordinates. -/
noncomputable def conjSign (e : K) (S : Equiv.Perm K) : K → ℝ :=
  fun z => phase hK (e^2) id (S z)

variable [Module (ZMod 2) K]

theorem conjSign_shift (ht : Gold.tr n e = 1) (shift : ∀ z, S (z+1) = S z + 1)
    (z : K) : conjSign hK e S (z+1) = -conjSign hK e S z := by
  unfold conjSign
  rw [shift, scale_flip hK ht]

theorem conjSign_abs (e z : K) : |conjSign hK e S z| = 1 := phase_abs hK _ _ _

end KeyAlternating.CompactOdd
