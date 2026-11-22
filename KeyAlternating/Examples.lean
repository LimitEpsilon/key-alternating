import KeyAlternating.Mixing

/-!
# The cube map on 𝔽₈

This file gives a public permutation that satisfies condition (★), and applies the bound to it.
The permutation is `x ↦ x ^ 3` on the field with 8 elements. The kernel checks condition (★)
with `decide`. `ExamplesF32.lean` uses the same tools for the field with 32 elements.

## Main definitions

* `V`: the vectors of `n` bits, with XOR as addition.
* `powMap`: the power map `x ↦ x ^ e` of the field `𝔽₂[X] / (poly)`, on vectors of bits.
* `cube3`: the cube map on 𝔽₈, as a permutation.

## Main results

* `star_cube3`: the cube map on 𝔽₈ satisfies condition (★).
-/

namespace KeyAlternating.Examples

/-- The vectors of `n` bits. Addition is XOR. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- The number with the bits of `v`, with bit `i` of weight `2 ^ i`. -/
def toNat {n : ℕ} (v : V n) : ℕ := ∑ i : Fin n, (v i).val * 2 ^ (i : ℕ)

/-- The vector of the `n` lowest bits of `k`. -/
def ofNat (n k : ℕ) : V n := fun i => ((k / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2)

/-- The product with `X` in `𝔽₂[X] / (poly)`. The polynomial `poly` has degree `n` and is a
mask of bits. -/
def xtime (n poly x : ℕ) : ℕ := if 2 ^ n ≤ 2 * x then (2 * x) ^^^ poly else 2 * x

/-- The product of `x` and `b` in `𝔽₂[X] / (poly)`. The first argument is the number of bits
of `b` that the product reads. -/
def gfMulAux (n poly : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, b => (if b % 2 = 1 then x else 0) ^^^ gfMulAux n poly k (xtime n poly x) (b / 2)

/-- The product in `𝔽₂[X] / (poly)` of two elements of `n` bits. -/
def gfMul (n poly a b : ℕ) : ℕ := gfMulAux n poly n a b

/-- The power `a ^ e` in `𝔽₂[X] / (poly)`. -/
def gfPow (n poly a : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => gfMul n poly (gfPow n poly a e) a

/-- The power map `x ↦ x ^ e` of the field `𝔽₂[X] / (poly)`, as a map on vectors of bits. -/
def powMap (n poly e : ℕ) (v : V n) : V n := ofNat n (gfPow n poly (toNat v) e)

/-! ### The field with 8 elements, `poly = X³ + X + 1` -/

/-- The cube map `x ↦ x ^ 3` on 𝔽₈. Its inverse is `x ↦ x ^ 5`. -/
def cube3 : Equiv.Perm (V 3) where
  toFun := powMap 3 0b1011 3
  invFun := powMap 3 0b1011 5
  left_inv := by intro v; revert v; decide
  right_inv := by intro v; revert v; decide

/-- The cube map on 𝔽₈ satisfies condition (★). The kernel checks it with `decide`. -/
theorem star_cube3 : Star cube3 := by decide

/-- The bound for the cipher with `r + 1` rounds on 𝔽₈ with the cube map. -/
example (r : ℕ) {x x' : V 3} (hx : x ≠ x') :
    tv (law fun K : Fin (r + 1) → V 3 => (cipher cube3 (r + 1) K x, cipher cube3 (r + 1) K x'))
      (unifPair (V 3)) ≤ 1 / 2 * Real.sqrt ((8 - 2) / 8 ^ r) := by
  simpa using tv_pair_le cube3 star_cube3 r hx

end KeyAlternating.Examples
