import KeyAlternating.Compact.FastOdd

/-!
# The physical bit exchange

Pair the mask transformation with an arbitrary input. Only the two
trace bits and the pairing with the added bit survive the transpose.
-/

open Module

namespace KeyAlternating

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I]
    (d : I ≃+ Dual (ZMod 2) I)

local notation "t" => (traceDual hK hn)

private lemma transpose_masks (e : K) (bit : I) (he : t e e = 1) (j z : K) (b : I) :
    transposeMap (pairDual t (pairDual t d)) (masks (t e) e bit he) (j,z,b) =
      let h := t e (j+z)
      (j + h • e, z + (h + d b bit) • e, b) := by
  let D := pairDual t (pairDual t d)
  let M := masks (t e) e bit he
  have apply (u v : K × K × I) : D (transposeMap D M u) v = D u (M v) := by
    unfold transposeMap
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    rfl
  let h := t e (j+z)
  refine D.injective (LinearMap.ext ?_)
  rintro ⟨p,q,c⟩
  rw [apply]
  change t j (exchange (t e) e p q) + (t z (exchange (t e) e q p) +
    d b (c + (t e q) • bit)) = t (j + h • e) p + (t (z + (h + d b bit) • e) q + d b c)
  rw [traceDual_symm hK hn (j + h • e) p, traceDual_symm hK hn (z + (h + d b bit) • e) q]
  simp only [exchange, dropBit, h, map_add, map_smul, smul_eq_mul]
  rw [traceDual_symm hK hn p j, traceDual_symm hK hn q z, traceDual_symm hK hn j e,
    traceDual_symm hK hn z e, traceDual_symm hK hn p e, traceDual_symm hK hn q e]
  ring

/-- At even widths the two words exchange their selected trace bits. -/
theorem CompactMultiplier.evenOrder_apply {e : K} (he : Gold.tr n e = 1) (j z : K) (b : Unit) :
    CompactMultiplier.evenOrder hK hn he (j,z,b) =
      let h := t e (j+z)
      (j + h • e, z + h • e, b) := by
  unfold CompactMultiplier.evenOrder
  rw [transpose_masks]
  have hz (f : Dual (ZMod 2) Unit) (u : Unit) : f u = 0 := by
    rw [Subsingleton.elim u 0, map_zero]
  simp only [hz, add_zero]

/-- An additional bit changes the second word by its pairing with the bit mask. -/
theorem CompactOdd.oddOrder_apply (e : K) (bit : I) (he : t e e = 1) (j z : K) (b : I) :
    CompactOdd.oddOrder hK hn d e bit he (j,z,b) =
      let h := t e (j+z)
      (j + h • e, z + (h + d b bit) • e, b) :=
  transpose_masks hK hn d e bit he j z b

/-- For a binary bit and mask one, the added scalar is the bit itself. -/
theorem CompactOdd.oddOrder_bit_apply (d : ZMod 2 ≃+ Dual (ZMod 2) (ZMod 2)) (e : K)
    (he : t e e = 1) (j z : K) (b : ZMod 2) :
    CompactOdd.oddOrder hK hn d e 1 he (j,z,b) =
      let h := t e (j+z)
      (j + h • e, z + (h + b) • e, b) := by
  have hb : d b 1 = b := by
    by_cases h : b = 0
    · simp [h]
    have h' : d b 1 ≠ 0 := by
      intro h₀
      apply h
      apply d.injective
      rw [map_zero]
      exact LinearMap.ext fun x => by simpa [h₀] using (d b).map_smul x (1 : ZMod 2)
    exact (ZMod2_eq_one_of_ne_zero h').trans (ZMod2_eq_one_of_ne_zero h).symm
  rw [CompactOdd.oddOrder_apply, hb]

end KeyAlternating
