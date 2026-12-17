import KeyAlternating.Gap

/-!
# The projection onto the centered functions on nonzero differences

The projection kills the isolated coordinate and the constant direction.
Its trace is the dimension of the remaining space.
-/

open Finset Matrix MatrixOrder

set_option linter.unusedSectionVars false

namespace KeyAlternating

/-- The trace of a product of two positive semidefinite real matrices is at least 0. Write the
second matrix as `S * S` with `S` its square root. -/
lemma trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  set S := CFC.sqrt Y
  have hS : S * S = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hSa : Sᴴ = S := (CFC.sqrt_nonneg Y).isSelfAdjoint.star_eq
  have h := (hX.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hSa] at h
  rw [← hS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simpa [Matrix.mul_assoc] using h

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℝ)

local notation "E" => Finset.erase (Finset.univ : Finset V) 0

/-- A double sum of a function that vanishes on the row 0 and the column 0 is a sum over
`E × E`. -/
lemma sum_sum_eq_erase (F : V → V → ℝ) (h : ∀ a b, (a = 0 ∨ b = 0) → F a b = 0) :
    ∑ a, ∑ b, F a b = ∑ a ∈ E, ∑ b ∈ E, F a b := by
  rw [sum_eq_sum_erase (f := fun a => ∑ b, F a b)
    (Finset.sum_eq_zero fun b _ => h 0 b (Or.inl rfl))]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact sum_eq_sum_erase (h a 0 (Or.inr rfl))

/-- The matrix of `proj`. -/
noncomputable def projM : Matrix V V ℝ :=
  fun a a' => if a = 0 ∨ a' = 0 then 0 else ((if a = a' then 1 else 0) - 1 / (N - 1))

lemma projM_isHermitian : (projM : Matrix V V ℝ).IsHermitian := by
  ext a a'
  simp only [conjTranspose_apply, projM, star_trivial]
  by_cases h : a = 0 ∨ a' = 0
  · rw [ite_eq_left h, ite_eq_left (h.symm)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    by_cases he : a = a' <;> simp [he, eq_comm]

/-- The quadratic form of `projM` is the squared norm of the projection. -/
lemma dot_projM (hN : 2 ≤ Fintype.card V) (x : V → ℝ) :
    star x ⬝ᵥ (projM *ᵥ x) = ∑ y, proj x y ^ 2 := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [sum_sq_proj hN]
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
  rw [sum_sum_eq_erase _ (fun a b h => by simp [projM, h])]
  have e : ∀ a ∈ E, ∑ b ∈ E, x a * (projM a b * x b) =
      x a ^ 2 - x a * (∑ b ∈ E, x b) / (N - 1) := by
    intro a ha
    have e' : ∀ b ∈ E, x a * (projM a b * x b) =
        (if a = b then x a * x b else 0) - x a * x b / (N - 1) := fun b hb => by
      simp only [projM, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb, or_self, ite_false]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e', Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left ha,
      ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  ring

/-- The trace of `projM * projM` is `N - 2`. -/
lemma trace_projM_projM (hN : 2 ≤ Fintype.card V) :
    (projM * projM : Matrix V V ℝ).trace = N - 2 := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_sum_eq_erase _ (fun a b h => by rcases h with h | h <;> simp [projM, h])]
  have e : ∀ a ∈ E, ∑ b ∈ E, projM a b * projM b a = 1 - 1 / (N - 1) := by
    intro a ha
    have e' : ∀ b ∈ E, (projM a b * projM b a : ℝ) =
        (if a = b then 1 - 2 / (N - 1) else 0) + 1 / (N - 1) ^ 2 := fun b hb => by
      simp only [projM, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb, or_self, ite_false]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        field_simp; ring
      · simp only [hab, Ne.symm hab, ite_false]
        field_simp; ring
    rw [Finset.sum_congr rfl e', Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left ha,
      Finset.sum_const, nsmul_eq_mul, card_erase_zero]
    field_simp; ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, card_erase_zero]
  field_simp; ring

/-- `projM * projM = projM`. -/
lemma projM_mul_projM : (projM * projM : Matrix V V ℝ) = projM := by
  ext a a'
  rw [Matrix.mul_apply]
  by_cases h : a = 0 ∨ a' = 0
  · rcases h with h | h <;> simp [projM, h]
  · push Not at h
    have hN1 : (N - 1) ≠ 0 := by
      have : (1 : ℝ) < N := by
        have := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a, 0, h.1⟩⟩
        exact_mod_cast this
      linarith
    rw [sum_eq_sum_erase (f := fun b => projM a b * projM b a') (by simp [projM])]
    have e : ∀ b ∈ E, projM a b * projM b a' = (if a = b then (if b = a' then 1 else 0) else 0)
        - (if a = b then 1 else 0) / (N - 1) - (if b = a' then 1 else 0) / (N - 1)
        + (1 / (N - 1)) ^ 2 := fun b hb => by
      simp only [projM, h.1, h.2, Finset.ne_of_mem_erase hb, or_self, ite_false]
      split_ifs <;> ring
    have ha : a ∈ E := Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ a⟩
    have ha' : a' ∈ E := Finset.mem_erase.mpr ⟨h.2, Finset.mem_univ a'⟩
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left ha, ← Finset.sum_div,
      ← Finset.sum_div, Finset.sum_ite_eq, ite_eq_left ha, Finset.sum_ite_eq', ite_eq_left ha',
      Finset.sum_const, nsmul_eq_mul, card_erase_zero]
    simp only [projM, h.1, h.2, or_self, ite_false]
    field_simp
    split_ifs <;> ring

/-- `projM` acts on a vector as the projection `proj`. -/
lemma projM_mulVec (x : V → ℝ) : (projM : Matrix V V ℝ) *ᵥ x = proj x := by
  ext y
  simp only [mulVec, dotProduct]
  by_cases hy : y = 0
  · simp [projM, proj, hy]
  · rw [sum_eq_sum_erase (f := fun a => projM y a * x a) (by simp [projM])]
    have e : ∀ a ∈ E, projM y a * x a = (if y = a then x a else 0) - x a / (N - 1) :=
      fun a ha => by
        simp only [projM, hy, Finset.ne_of_mem_erase ha, or_self, ite_false]
        split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩), ← Finset.sum_div, proj,
      ite_eq_right hy]

end KeyAlternating
