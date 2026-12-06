import KeyAlternating.Gap

/-!
# Slow, fast and spread: a trade-off for the deviation `Δ`

Let `Λ` be the largest and `-μ` the smallest eigenvalue of the deviation `Δ = G - N * (I + J)`
on the vectors with sum 0. A large `Λ` is a slow direction of the difference chain. A large `μ`
is a fast direction: one step almost removes it. This file shows that the spread `‖Δ‖_F ^ 2` of
the deviation forces one of them:

`‖Δ‖_F ^ 2 ≤ (N - 2) * Λ * μ + (Λ - μ) * tr Δ`.

For an APN permutation `tr Δ = 0`, so `Λ * μ ≥ ‖Δ‖_F ^ 2 / (N - 2)`.

## Main definitions

* `deltaM`, `projM`: the matrices of `Δ` and of the projection `proj` of `Gap.lean`.
* `gramM`: the Gram matrix `G = Δ + N * projM` on the vectors with sum 0.

## Main results

* `trace_mul_nonneg`: the trace of a product of two positive semidefinite matrices is at least 0.
* `spread_le`: the trade-off, with `Λ` and `μ` given by bounds on one step.
* `spread_le_of_apn`: the trade-off for an APN permutation.
* `cube_le`: `tr Δ ^ 3 ≤ Λ * ‖Δ‖_F ^ 2`, so a positive third moment forces a slow direction.
* `moment_le`, `pow_trace_le`: the power family `tr (Δ * G ^ (k + 1)) ≤ Λ * tr (G ^ (k + 1))`, that is
  `tr (G ^ (k + 2)) ≤ N ^ 2 * c * tr (G ^ (k + 1))`. The ratio tends to `N ^ 2 * σ ^ 2`.
* `trace_deltaM_mul_gramM_pow`: the binomial expansion of `tr (Δ * G ^ k)` in the moments of `Δ`.

## Notes

The proofs do not use eigenvalues. The matrix `Λ * proj - Δ` is positive semidefinite
(`slow_posSemidef`). So is `Δ + μ * proj` for the trade-off, and `Δ ^ 2` for the third moment.
The trace of a product of two such matrices is at least 0. Expand this trace.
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

/-- The matrix of `Δ`, with the row 0 and the column 0 set to 0. -/
noncomputable def deltaM (P : Equiv.Perm V) : Matrix V V ℝ :=
  fun a a' => if a = 0 ∨ a' = 0 then 0 else (delta P a a' : ℝ)

/-- The matrix of `proj`. -/
noncomputable def projM : Matrix V V ℝ :=
  fun a a' => if a = 0 ∨ a' = 0 then 0 else ((if a = a' then 1 else 0) - 1 / (N - 1))

lemma deltaM_isHermitian (P : Equiv.Perm V) : (deltaM P).IsHermitian := by
  ext a a'
  simp only [conjTranspose_apply, deltaM, star_trivial]
  by_cases h : a = 0 ∨ a' = 0
  · rw [ite_eq_left h, ite_eq_left (h.symm)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), delta_comm]

lemma projM_isHermitian : (projM : Matrix V V ℝ).IsHermitian := by
  ext a a'
  simp only [conjTranspose_apply, projM, star_trivial]
  by_cases h : a = 0 ∨ a' = 0
  · rw [ite_eq_left h, ite_eq_left (h.symm)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    by_cases he : a = a' <;> simp [he, eq_comm]

/-- The quadratic form of `deltaM` is the quadratic form of `Δ` at the projection. -/
lemma dot_deltaM (P : Equiv.Perm V) (x : V → ℝ) :
    star x ⬝ᵥ (deltaM P *ᵥ x) = ∑ a, ∑ a', proj x a * proj x a' * (delta P a a' : ℝ) := by
  rw [quad_proj]
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
  rw [sum_sum_eq_erase _ (fun a b h => by simp [deltaM, h])]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
  simp only [deltaM, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase ha', or_self, ite_false]
  ring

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

/-- `projM * deltaM = deltaM`, because the columns of `Δ` have sum 0 over `E`. -/
lemma projM_mul_deltaM (P : Equiv.Perm V) : projM * deltaM P = deltaM P := by
  ext a a'
  rw [Matrix.mul_apply]
  by_cases h : a = 0 ∨ a' = 0
  · rcases h with h | h <;> simp [projM, deltaM, h]
  · push Not at h
    rw [sum_eq_sum_erase (f := fun b => projM a b * deltaM P b a') (by simp [projM])]
    have e : ∀ b ∈ E, projM a b * deltaM P b a' =
        (if a = b then (delta P b a' : ℝ) else 0) - (delta P a' b : ℝ) / (N - 1) := fun b hb => by
      simp only [projM, deltaM, h.1, h.2, Finset.ne_of_mem_erase hb, or_self, ite_false,
        delta_comm P b a']
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ a⟩), ← Finset.sum_div,
      sum_delta_real P h.2]
    simp [deltaM, h.1, h.2]

/-- The trace of `projM * deltaM` is the trace of `Δ` on `E`. -/
lemma trace_projM_deltaM (P : Equiv.Perm V) :
    (projM * deltaM P).trace = ∑ a ∈ E, (delta P a a : ℝ) := by
  rw [projM_mul_deltaM, Matrix.trace, sum_eq_sum_erase (by simp [deltaM])]
  exact Finset.sum_congr rfl fun a ha => by simp [deltaM, Finset.ne_of_mem_erase ha]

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

/-- The trace of `deltaM * deltaM` is the squared Frobenius norm of `Δ` on `E`. -/
lemma trace_deltaM_deltaM (P : Equiv.Perm V) :
    (deltaM P * deltaM P).trace = ∑ a ∈ E, ∑ b ∈ E, (delta P a b : ℝ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_sum_eq_erase _ (fun a b h => by rcases h with h | h <;> simp [deltaM, h])]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [deltaM, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb, or_self, ite_false,
    delta_comm P b a, sq]

/-- The slow bound as a matrix inequality: if one step contracts by `c`, then
`(N ^ 2 * c - N) * projM - deltaM` is positive semidefinite. -/
lemma slow_posSemidef (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c) :
    ((N ^ 2 * c - N) • projM - deltaM P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (projM_isHermitian.smul (IsSelfAdjoint.all _)).sub (deltaM_isHermitian P)
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dot_projM hN,
      dot_deltaM, smul_eq_mul]
    have := (contracts_iff_delta P c).mp hc (proj x) (proj_zero x) (sum_proj hN x)
    linarith

/-- **Slow, fast and spread.** Let `N ≥ 3`. Assume that one step contracts by `c`, so the slow
bound is `Λ = N ^ 2 * c - N`. Assume that one step keeps at least the factor `(N - μ) / N ^ 2` of
each squared norm, which is the fast bound `μ`. Then
`‖Δ‖_F ^ 2 ≤ (N - 2) * Λ * μ + (Λ - μ) * tr Δ` on the nonzero differences. -/
theorem spread_le (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c μ : ℝ} (hc : Contracts P c)
    (hfast : ∀ h : V → ℝ, h 0 = 0 → ∑ a, h a = 0 →
      (N - μ) * ∑ a, h a ^ 2 ≤ N ^ 2 * ∑ b, (∑ a, h a * kernel P a b) ^ 2) :
    ∑ a ∈ E, ∑ b ∈ E, (delta P a b : ℝ) ^ 2 ≤
      (N - 2) * (N ^ 2 * c - N) * μ + ((N ^ 2 * c - N) - μ) * ∑ a ∈ E, (delta P a a : ℝ) := by
  have hN2 : 2 ≤ Fintype.card V := by omega
  set L := N ^ 2 * c - N
  -- The fast bound on the quadratic form of `Δ`.
  have hfast' : ∀ h : V → ℝ, h 0 = 0 → ∑ a, h a = 0 →
      -μ * ∑ a, h a ^ 2 ≤ ∑ a, ∑ a', h a * h a' * (delta P a a' : ℝ) := by
    intro h h0 hs
    have e := sum_sq_step_delta P h h0 hs
    have := hfast h h0 hs
    linarith
  -- The two positive semidefinite matrices.
  have hX : (L • projM - deltaM P).PosSemidef := slow_posSemidef P hN2 hc
  have hY : (deltaM P + μ • projM).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact (deltaM_isHermitian P).add (projM_isHermitian.smul (IsSelfAdjoint.all μ))
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dot_projM hN2,
        dot_deltaM, smul_eq_mul]
      have := hfast' (proj x) (proj_zero x) (sum_proj hN2 x)
      linarith
  -- Expand the trace of the product.
  have htr := trace_mul_nonneg hX hY
  have hexp : ((L • projM - deltaM P) * (deltaM P + μ • projM)).trace =
      L * (projM * deltaM P).trace + L * μ * (projM * projM : Matrix V V ℝ).trace
        - (deltaM P * deltaM P).trace - μ * (deltaM P * projM).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hexp, Matrix.trace_mul_comm (deltaM P) projM, trace_projM_deltaM, trace_projM_projM hN2,
    trace_deltaM_deltaM] at htr
  nlinarith

/-- **Slow, fast and spread, APN case.** For an APN permutation, `tr Δ = 0`, so
`‖Δ‖_F ^ 2 ≤ (N - 2) * Λ * μ`. -/
theorem spread_le_of_apn (P : Equiv.Perm V) (hP : APN P) (hN : 3 ≤ Fintype.card V) {c μ : ℝ}
    (hc : Contracts P c)
    (hfast : ∀ h : V → ℝ, h 0 = 0 → ∑ a, h a = 0 →
      (N - μ) * ∑ a, h a ^ 2 ≤ N ^ 2 * ∑ b, (∑ a, h a * kernel P a b) ^ 2) :
    ∑ a ∈ E, ∑ b ∈ E, (delta P a b : ℝ) ^ 2 ≤ (N - 2) * (N ^ 2 * c - N) * μ := by
  have h := spread_le P hN hc hfast
  have htr : ∑ a ∈ E, (delta P a a : ℝ) = 0 :=
    Finset.sum_eq_zero fun a ha => by
      rw [delta_diag_of_apn P hP (Finset.ne_of_mem_erase ha)]; simp
  rw [htr, mul_zero, add_zero] at h
  exact h

/-- The trace of `deltaM ^ 3` is the signed count of triangles of `Δ` on `E`. -/
lemma trace_deltaM_cube (P : Equiv.Perm V) :
    (deltaM P * deltaM P * deltaM P).trace =
      ∑ a ∈ E, ∑ b ∈ E, ∑ d ∈ E, (delta P a b : ℝ) * delta P b d * delta P d a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [sum_eq_sum_erase (f := fun a => ∑ d, ∑ b, deltaM P a b * deltaM P b d * deltaM P d a)
    (by simp [deltaM])]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm, sum_eq_sum_erase (by simp [deltaM])]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [sum_eq_sum_erase (by simp [deltaM])]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [deltaM, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb, Finset.ne_of_mem_erase hd]

/-- **The third moment.** If one step contracts by `c` and `N ≥ 2`, then
`tr Δ ^ 3 ≤ (N ^ 2 * c - N) * ‖Δ‖_F ^ 2` on the nonzero differences. So a positive signed count
of triangles of `Δ` forces a slow direction: `Λ ≥ tr Δ ^ 3 / ‖Δ‖_F ^ 2`. -/
theorem cube_le (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c) :
    ∑ a ∈ E, ∑ b ∈ E, ∑ d ∈ E, (delta P a b : ℝ) * delta P b d * delta P d a ≤
      (N ^ 2 * c - N) * ∑ a ∈ E, ∑ b ∈ E, (delta P a b : ℝ) ^ 2 := by
  have hY : (deltaM P * deltaM P).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (deltaM P)
    rwa [(deltaM_isHermitian P).eq] at this
  have htr := trace_mul_nonneg (slow_posSemidef P hN hc) hY
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, ← Matrix.mul_assoc,
    projM_mul_deltaM, trace_deltaM_deltaM, ← Matrix.mul_assoc, trace_deltaM_cube,
    smul_eq_mul] at htr
  linarith

/-! ### Powers of the Gram matrix -/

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

/-- `deltaM * projM = deltaM`, the transpose of `projM_mul_deltaM`. -/
lemma deltaM_mul_projM (P : Equiv.Perm V) : deltaM P * projM = deltaM P := by
  have hd : (deltaM P)ᵀ = deltaM P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (deltaM_isHermitian P).eq
  have hp : (projM : Matrix V V ℝ)ᵀ = projM := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact projM_isHermitian.eq
  have h := congrArg Matrix.transpose (projM_mul_deltaM P)
  rwa [Matrix.transpose_mul, hd, hp] at h

/-- The Gram matrix on the vectors with sum 0: `G = Δ + N * projM`. -/
noncomputable def gramM (P : Equiv.Perm V) : Matrix V V ℝ := deltaM P + N • projM

/-- The Gram matrix is positive semidefinite: its quadratic form is `N ^ 2` times the squared
norm after one step. -/
lemma gramM_posSemidef (P : Equiv.Perm V) (hN : 2 ≤ Fintype.card V) :
    (gramM P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (deltaM_isHermitian P).add (projM_isHermitian.smul (IsSelfAdjoint.all _))
  · rw [gramM, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dot_deltaM, dot_projM hN, smul_eq_mul]
    have e := sum_sq_step_delta P (proj x) (proj_zero x) (sum_proj hN x)
    have : 0 ≤ N ^ 2 * ∑ b, (∑ a, proj x a * kernel P a b) ^ 2 := by positivity
    linarith

lemma projM_mul_gramM (P : Equiv.Perm V) : projM * gramM P = gramM P := by
  rw [gramM, Matrix.mul_add, Matrix.mul_smul, projM_mul_deltaM, projM_mul_projM]

/-- `projM` acts as the identity on the powers `G ^ (k + 1)`. -/
lemma projM_mul_gramM_pow (P : Equiv.Perm V) (k : ℕ) :
    projM * gramM P ^ (k + 1) = gramM P ^ (k + 1) := by
  rw [pow_succ', ← Matrix.mul_assoc, projM_mul_gramM]

/-- **The power family.** If one step contracts by `c` and `N ≥ 3`, then
`tr (Δ * G ^ (k + 1)) ≤ Λ * tr (G ^ (k + 1))` with `Λ = N ^ 2 * c - N`. -/
theorem moment_le (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    (k : ℕ) :
    (deltaM P * gramM P ^ (k + 1)).trace ≤ (N ^ 2 * c - N) * (gramM P ^ (k + 1)).trace := by
  have htr := trace_mul_nonneg (slow_posSemidef P (by omega) hc)
    ((gramM_posSemidef P (by omega)).pow (k + 1))
  rw [Matrix.sub_mul, Matrix.smul_mul, projM_mul_gramM_pow, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr
  linarith

/-- **Moment ratios.** If one step contracts by `c` and `N ≥ 3`, then
`tr (G ^ (k + 2)) ≤ N ^ 2 * c * tr (G ^ (k + 1))` for each `k`. As `k` grows, the ratio
`tr (G ^ (k + 2)) / tr (G ^ (k + 1))` tends to `N ^ 2 * σ ^ 2`. -/
theorem pow_trace_le (P : Equiv.Perm V) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    (k : ℕ) : (gramM P ^ (k + 2)).trace ≤ N ^ 2 * c * (gramM P ^ (k + 1)).trace := by
  have h := moment_le P hN hc k
  have e : (gramM P ^ (k + 2)).trace =
      (deltaM P * gramM P ^ (k + 1)).trace + N * (gramM P ^ (k + 1)).trace := by
    have e1 : gramM P * gramM P ^ (k + 1) =
        deltaM P * gramM P ^ (k + 1) + N • (projM * gramM P ^ (k + 1)) := by
      rw [show gramM P * gramM P ^ (k + 1) = (deltaM P + N • projM) * gramM P ^ (k + 1) from rfl,
        Matrix.add_mul, Matrix.smul_mul]
    rw [pow_succ' (gramM P) (k + 1), e1, projM_mul_gramM_pow, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  rw [e]
  linarith

/-- `Δ ^ (j + 1) * projM ^ r = Δ ^ (j + 1)`. -/
lemma deltaM_pow_mul_projM_pow (P : Equiv.Perm V) (j r : ℕ) :
    deltaM P ^ (j + 1) * projM ^ r = deltaM P ^ (j + 1) := by
  induction r with
  | zero => rw [pow_zero, Matrix.mul_one]
  | succ r ih =>
    rw [pow_succ projM r, ← Matrix.mul_assoc, ih, pow_succ (deltaM P) j, Matrix.mul_assoc,
      deltaM_mul_projM]

/-- **The expansion.** `tr (Δ * G ^ k)` is the sum of `C(k, j) * N ^ (k - j) * tr (Δ ^ (j + 1))`
over `j + (k - j) = k`. The term `j = 1` is the spread `‖Δ‖_F ^ 2`, and the term `j = 2` is the
third moment. -/
theorem trace_deltaM_mul_gramM_pow (P : Equiv.Perm V) (k : ℕ) :
    (deltaM P * gramM P ^ k).trace =
      ∑ m ∈ Finset.HasAntidiagonal.antidiagonal k, (k.choose m.1 : ℝ) * N ^ m.2 * (deltaM P ^ (m.1 + 1)).trace := by
  have hcomm : Commute (deltaM P) (N • projM) := by
    refine Commute.smul_right ?_ _
    rw [Commute, SemiconjBy, deltaM_mul_projM, projM_mul_deltaM]
  rw [gramM, hcomm.add_pow', Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_pow, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, ← Matrix.mul_assoc, ← pow_succ', deltaM_pow_mul_projM_pow, smul_eq_mul,
    nsmul_eq_mul]
  ring

end KeyAlternating
