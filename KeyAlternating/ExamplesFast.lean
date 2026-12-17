import KeyAlternating.FastCheck
import KeyAlternating.Crooked

/-!
# The eleventh power on the field with 128 elements

The table checks trust the Lean compiler.
-/

namespace KeyAlternating.ExamplesFast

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

/-- Each element of `XBits n` is its own negative, so `XBits n` is a vector space over `𝔽₂`. -/
instance (n : ℕ) : Module (ZMod 2) (XBits n) :=
  AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact BitVec.xor_self (w := n) (x := x)

/-- The power map `x ↦ x ^ e` of `𝔽₂[X] / (poly)`, on `XBits n`. -/
def powX (n poly e : ℕ) (x : XBits n) : XBits n :=
  (BitVec.ofNat n (gfPow n poly (BitVec.toNat (w := n) x) e) : BitVec n)

/-- The values of `f` on all bit vectors, as an array indexed by their values as numbers. -/
def tabulate {n : ℕ} (f : XBits n → XBits n) : Array (XBits n) :=
  Array.ofFn fun i : Fin (2 ^ n) => f (XBits.toFin.symm i)

/-- The value of a table at a bit vector. The checks use tables because the interpreter of
`native_decide` evaluates a power map slowly. -/
def lookup {n : ℕ} (T : Array (XBits n)) (x : XBits n) : XBits n :=
  T.getD (XBits.toFin x) 0

/-! ### The field with 128 elements, `poly = X⁷ + X + 1` -/

/-- The table of `x ↦ x ^ 11` on 𝔽₁₂₈. -/
def tbl11 : Array (XBits 7) := tabulate (powX 7 0b10000011 11)

/-- The table of `x ↦ x ^ 104` on 𝔽₁₂₈, the inverse of `x ↦ x ^ 11`. -/
def tbl104 : Array (XBits 7) := tabulate (powX 7 0b10000011 104)

/-- The map `x ↦ x ^ 11` of 𝔽₁₂₈, given by its table. -/
def pow11 : Equiv.Perm (XBits 7) where
  toFun := lookup tbl11
  invFun := lookup tbl104
  left_inv := by intro v; revert v; native_decide
  right_inv := by intro v; revert v; native_decide

/-- The table gives the map `x ↦ x ^ 11`. -/
theorem pow11_apply : ∀ x, pow11 x = powX 7 0b10000011 11 x := by native_decide

/-- The map `x ↦ x ^ 11` of 𝔽₁₂₈ satisfies condition (★). -/
theorem star_pow11 : Star pow11 := (star_iff_starTab _).mpr (by native_decide)

/-- For a crooked permutation, the set of `b` that are not output differences of a nonzero `a`
is closed under addition. That set is a hyperplane. -/
lemma Crooked.not_diff_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] {P : Equiv.Perm V} (hP : Crooked P) {a b c : V} (ha : a ≠ 0)
    (hb : ¬ ∃ u, P (u + a) - P u = b) (hc : ¬ ∃ u, P (u + a) - P u = c) :
    ¬ ∃ u, P (u + a) - P u = b + c := by
  rw [Crooked.normal_spec hP ha] at hb hc ⊢
  rw [map_add, ZMod2_eq_zero_of_ne_one hb, ZMod2_eq_zero_of_ne_one hc]
  decide

/-- The map `x ↦ x ^ 11` of 𝔽₁₂₈ is not crooked. A witness `a, b, c` has `b` and `c` outside
the output differences of `a`, but `b + c` inside. -/
theorem not_crooked_pow11 : ¬ Crooked pow11 := by
  intro hP
  have hw : ∃ a b c : XBits 7, a ≠ 0 ∧ (¬ ∃ u, pow11 (u + a) - pow11 u = b) ∧
      (¬ ∃ u, pow11 (u + a) - pow11 u = c) ∧ ∃ u, pow11 (u + a) - pow11 u = b + c := by
    native_decide
  obtain ⟨a, b, c, ha, hb, hc, hbc⟩ := hw
  exact Crooked.not_diff_add hP ha hb hc hbc

/-- Condition (★) does not imply that a permutation is crooked. -/
theorem star_not_crooked :
    ∃ P : Equiv.Perm (XBits 7), Star P ∧ ¬ Crooked P :=
  ⟨pow11, star_pow11, not_crooked_pow11⟩

end KeyAlternating.ExamplesFast
