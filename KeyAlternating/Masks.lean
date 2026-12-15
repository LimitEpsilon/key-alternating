import KeyAlternating.State

/-!
# The order of the masks

The linear map exchanges 1 bit of the data word with 1 bit of the tag.
Pairs of masks that differ by the selected word give the half sums in the recurrence.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K I : Type*} [AddCommGroup K] [Module (ZMod 2) K]
  [AddCommGroup I] [Module (ZMod 2) I]
variable (ℓ : Module.Dual (ZMod 2) K) (e : K) (bit : I)

/-- The projection onto the kernel of the selected form. -/
def dropBit (x : K) := x + ℓ x • e

/-- Exchange the selected bit of each word with the same bit of the other word. -/
def exchange (x y : K) := dropBit ℓ e x + ℓ y • e

lemma form_exchange (he : ℓ e = 1) (x y : K) : ℓ (exchange ℓ e x y) = ℓ y := by
  simp [exchange, dropBit, he, two_add_self]

lemma exchange_twice (he : ℓ e = 1) (x y : K) :
    exchange ℓ e (exchange ℓ e x y) (exchange ℓ e y x) = x := by
  unfold exchange dropBit
  simp only [map_add, map_smul, he, smul_eq_mul, mul_one, two_add_self, zero_add]
  simp only [add_assoc, ← add_smul, two_add_self, add_zero]

/-- The linear order of the masks for the two parities of the dimension. -/
def masks (he : ℓ e = 1) : (K × K × I) ≃+ (K × K × I) where
  toFun := fun (i,j,b) => (exchange ℓ e i j, exchange ℓ e j i, b + ℓ j • bit)
  invFun := fun (i,j,b) => (exchange ℓ e i j, exchange ℓ e j i, b + ℓ i • bit)
  left_inv := by
    rintro ⟨i,j,b⟩
    simp [exchange_twice ℓ e he, form_exchange ℓ e he, add_assoc, two_add_self]
  right_inv := by
    rintro ⟨i,j,b⟩
    simp [exchange_twice ℓ e he, form_exchange ℓ e he, add_assoc, two_add_self]
  map_add' := by
    rintro ⟨i,j,b⟩ ⟨i',j',b'⟩
    simp only [Prod.mk_add_mk, exchange, dropBit, map_add, add_smul, Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩

variable [Fintype K] [Fintype I] [DecidableEq K]

/-- A sum over the word splits into pairs with one index in each half. -/
lemma pair_sum (he : ℓ e = 1) (i : K) (f : K → ℝ) :
    ∑ j, f j = ∑ z ∈ univ.filter (fun z => ℓ z = ℓ i),
      (f (dropBit ℓ e z) + f (dropBit ℓ e z + e)) := by
  have h (z : K) (hz : ℓ z = ℓ i) :
      f (dropBit ℓ e z) + f (dropBit ℓ e z + e) = f z + f (z+e) := by
    rcases (show ℓ i = 0 ∨ ℓ i = 1 from or_iff_not_imp_left.mpr ZMod2_eq_one_of_ne_zero) with hi|hi
    · simp [dropBit, hz, hi]
    · simp [dropBit, hz, hi, add_assoc, two_add_self]; exact add_comm _ _
  rw [sum_congr rfl (fun z hz => h z (mem_filter.mp hz).2), sum_add_distrib]
  have alt (z : K) : ℓ (z+e) ≠ ℓ i ↔ ℓ z = ℓ i := by
    rw [map_add, he]
    generalize ℓ z = x
    generalize ℓ i = y
    revert x y
    decide
  have a : (∑ z ∈ univ.filter (fun z => ℓ z ≠ ℓ i), f z) =
      ∑ z ∈ univ.filter (fun z => ℓ z = ℓ i), f (z+e) := by
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.addRight e)]
    simp only [Equiv.coe_addRight, alt]
  rw [← a]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- The state in the order that the next step reads. -/
noncomputable def ordered (v : State K I) (ξ : K → ℝ) (s : ℝ) (i j : K) (b : I) :=
  v.read ξ s (exchange ℓ e i j) (exchange ℓ e j i) (b + ℓ j • bit)

/-- The weighted mean of an array on one half of the field. -/
noncomputable def half (w : K → ℝ) (p : K → I → ℝ) (t : ZMod 2) :=
  2 / (l*r) * ∑ z ∈ univ.filter (fun z => ℓ z = t), w z * ∑ b, p z b

/-- The exceptional column contributes only on the half that contains 0. -/
noncomputable def special (v : State K I) (i : K) (b : I) :=
  if ℓ i = 0 then v.h i b + v.h (i+e) (b+bit) else 0

lemma invariant_drop (w : K → ℝ) (hw : ∀ i, w (i+e) = w i) (i : K) :
    w (dropBit ℓ e i) = w i := by
  rcases (show ℓ i = 0 ∨ ℓ i = 1 from or_iff_not_imp_left.mpr ZMod2_eq_one_of_ne_zero)
    with hi | hi <;> simp [dropBit, hi, hw]

/-- The pair with second word `z` has first words that differ by `e`. -/
lemma order_pair (he : ℓ e = 1) (v : State K I) (ξ : K → ℝ) (s : ℝ)
    (i z : K) (b : I) (hz : ℓ z = ℓ i) :
    ordered ℓ e bit v ξ s i (dropBit ℓ e z) b = v.read ξ s (dropBit ℓ e i) z b ∧
    ordered ℓ e bit v ξ s i (dropBit ℓ e z + e) b =
      v.read ξ s (dropBit ℓ e i + e) z (b+bit) := by
  have h0 : ℓ (dropBit ℓ e z) = 0 := by simp [dropBit, he, two_add_self]
  have h1 : ℓ (dropBit ℓ e z + e) = 1 := by rw [map_add, h0, he, zero_add]
  have h2 : dropBit ℓ e z + ℓ i • e = z := by
    simp [dropBit, hz, add_assoc, two_add_self]
  have h3 : dropBit ℓ e (dropBit ℓ e z) = dropBit ℓ e z := by
    change dropBit ℓ e z + ℓ (dropBit ℓ e z) • e = _
    rw [h0, zero_smul, add_zero]
  have h4 : dropBit ℓ e (dropBit ℓ e z + e) = dropBit ℓ e z := by
    change dropBit ℓ e z + e + ℓ (dropBit ℓ e z + e) • e = _
    rw [h1, one_smul, add_assoc, two_add_self, add_zero]
  simp only [ordered, exchange, h0, h1, h3, h4, zero_smul, one_smul, add_zero, h2, and_self]

/-- Each signed row sum depends on 2 weighted means and the exceptional column.
The constant weight gives the ordinary row sum. -/
theorem signedRow_ordered [Nonempty I] (he : ℓ e = 1)
    (flip : ∀ (f : I → ℝ) (b : I), f b + f (b+bit) = 2 / l * ∑ c, f c)
    (v : State K I) (hE : ∀ b, v.E b + v.E (b+bit) = 0)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (ξ w : K → ℝ) (hξ : ∀ i, ξ (i+e) = ξ i) (hw : ∀ i, w (i+e) = w i)
    (hw0 : w 0 = 1) {s : ℝ} (hs : 0 < s) (i : K) (b : I) :
    s * signedRow (ordered ℓ e bit v ξ s) w i b =
      half ℓ w v.p (ℓ i) + ξ i * half ℓ w v.q (ℓ i) + special ℓ e bit v i b := by
  have hr : 0 < r := by positivity
  have hl : 0 < l := by positivity
  let g := fun j => w j * ordered ℓ e bit v ξ s i j b
  have term (z : K) (hz : ℓ z = ℓ i) :
      s * (g (dropBit ℓ e z) + g (dropBit ℓ e z + e)) =
        2 / (l*r) * (w z * ∑ c, v.p z c) + ξ i * (2 / (l*r) * (w z * ∑ c, v.q z c)) +
        if z = 0 then v.h i b + v.h (i+e) (b+bit) else 0 := by
    obtain ⟨e₁,e₂⟩ := order_pair ℓ e bit he v ξ s i z b hz
    unfold g
    rw [e₁,e₂, hw, invariant_drop ℓ e w hw]
    by_cases h : z = 0
    · subst z
      have hi : ℓ i = 0 := hz.symm.trans (map_zero _)
      simp [State.read, hp, hq, hw0, dropBit, hi]
      field_simp
    simp only [State.read, h, ite_false, add_zero, hξ, invariant_drop ℓ e ξ hξ]
    rw [show v.E (b+bit) = -v.E b by linarith [hE b]]
    have p := flip (v.p z) b
    have q := flip (v.q z) b
    field_simp at p q ⊢
    linear_combination w z * p + ξ i * w z * q
  rw [signedRow, pair_sum ℓ e he i, mul_sum]
  rw [sum_congr rfl (fun z hz => term z (mem_filter.mp hz).2)]
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_filter, mem_univ, true_and,
    map_zero, half, special, eq_comm (a := (0 : ZMod 2))]

end KeyAlternating.Fast
