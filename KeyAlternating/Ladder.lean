import KeyAlternating.StarEven
import KeyAlternating.Spread

/-!
# The ladder: short cycles under condition (★ₑ)

Assume condition (★ₑ): the difference table is `J + H + 2 * R` on the nonzero differences, with
`H * Hᵀ = N * I - J` and `R` the permutation matrix of `π`. The exact formula of `StarEven.lean`
gives `N ^ 2 * ‖h M‖ ^ 2 = (N + 4) * ‖h‖ ^ 2 + 4 * ⟪h H, h ∘ π⁻¹⟫`. The cross term is the quadratic
form of the twist matrix `T a a' = (H a (π a') + H a' (π a)) / 2`. On the vectors with sum 0, the
form of `T` lies between `-√N` and `√N`. So the one-step factor depends only on how far the
spectrum of `T` reaches toward its ceiling `√N`.

This file gives a ladder of trace inequalities for `T`. Each rung uses the traces of powers of
`T`, that is, counts of short closed walks. The first rung uses the twist number
`τ = Σ H a (π a') * H a' (π a)`. It gives `N ^ 2 * σ ^ 2 ≥ N + 2 * √N + 4 - 2 * K` when
`τ ≥ -K * N * √N`. So if the twist is not strongly negative, `N * σ` is near `√N + 1` or more.

## Main definitions

* `StarEven.twist`: the twist number `τ`.
* `StarEven.twistM`: the matrix of `T`, shifted by `J / (N - 1)` so that its rows have sum 0.

## Main results

* `StarEven.contracts_iff_twist`: one step contracts by `c` if and only if `T ≤ γ` on the vectors
  with sum 0, where `N ^ 2 * c = N + 4 + 4 * γ`.
* `StarEven.dot_twistM`: the quadratic form of `twistM` is the cross term at the projection.
* `StarEven.trace_twistM`, `StarEven.trace_twistM_mul_self`: `tr T = N` and
  `tr T ^ 2 = ((N - 1) ^ 2 + τ) / 2 - 1` on the vectors with sum 0.
* `StarEven.ladder`: `tr ((T + √N) * Zᴴ * (γ - T) * Z) ≥ 0` for each matrix `Z`, where one step
  contracts by `(N + 4 + 4 * γ) / N ^ 2`. With `Z` a polynomial in `T`, these are all the rungs.
* `StarEven.rung`: the rung `Z = 1`.
* `StarEven.rung_of_twist`: the rung in the form `N ^ 2 * c ≥ N + 2 * √N + 4 - 2 * K`.

## Notes

The proofs do not use eigenvalues. The matrices `T + √N * projM` and `γ * projM - T` are positive
semidefinite, and the trace of a product of two such matrices is at least 0.
-/

open Finset Matrix MatrixOrder

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℝ)

local notation "E" => Finset.erase (Finset.univ : Finset V) 0

namespace StarEven

variable {P π : Equiv.Perm V}

/-! ### Row and column sums of `H` -/

private lemma ddt_row_zero (P : Equiv.Perm V) {a : V} (ha : a ≠ 0) : ddt P a 0 = 0 := by
  rw [ddt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx; apply ha
  exact add_eq_left.mp (P.injective (sub_eq_zero.mp hx))

private lemma ddt_col_zero (P : Equiv.Perm V) {b : V} (hb : b ≠ 0) : ddt P 0 b = 0 := by
  rw [ddt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx; apply hb; rw [← hx]; simp

/-- A permutation that fixes 0 permutes `E`. -/
lemma sum_erase_comp (hπ : π 0 = 0) (f : V → ℝ) : ∑ a ∈ E, f (π a) = ∑ b ∈ E, f b := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    hπ, Equiv.sum_comp π f]

lemma hmat_real (a b : V) :
    (hmat P π a b : ℝ) = ddt P a b - 1 - 2 * (if b = π a then 1 else 0) := by
  simp only [hmat]; push_cast; ring

lemma ne_zero_of_ne (hP : StarEven P π) {a : V} (ha : a ≠ 0) : π a ≠ 0 := by
  rw [← hP.1]; exact fun h => ha (π.injective h)

/-- The entry of `H` at the entry 4 is 1. -/
lemma hmat_self (hP : StarEven P π) {a : V} (ha : a ≠ 0) : (hmat P π a (π a) : ℝ) = 1 := by
  rw [hmat_real, hP.2.1 a ha]; norm_num

/-- Each row of `H` has sum `-1` over `E`. -/
lemma sum_hmat_row (hP : StarEven P π) {a : V} (ha : a ≠ 0) :
    ∑ b ∈ E, (hmat P π a b : ℝ) = -1 := by
  have hrow : ∑ b, (ddt P a b : ℝ) = N := by exact_mod_cast sum_ddt_right P a
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp_rw [hmat_real]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ddt_row_zero P ha, ite_eq_right (Ne.symm (ne_zero_of_ne hP ha))]
  push_cast; ring

/-- Each column of `H` at a nonzero difference has sum `-1` over `E`. -/
lemma sum_hmat_col (hP : StarEven P π) {b : V} (hb : b ≠ 0) :
    ∑ a ∈ E, (hmat P π a b : ℝ) = -1 := by
  have hcol : ∑ a, (ddt P a b : ℝ) = N := sum_ddt_left P b
  have hiff : ∀ a, (b = π a) ↔ (a = π.symm b) := fun a => by
    rw [Equiv.eq_symm_apply, eq_comm]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp_rw [hmat_real, hiff]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ddt_col_zero P hb]
  have h0 : (0 : V) ≠ π.symm b := by
    intro h; apply hb; rw [← Equiv.apply_symm_apply π b, ← h, hP.1]
  rw [ite_eq_right h0]
  push_cast; ring

/-- The rows of `H * Rᵀ` are orthogonal with squared norm `N - 1`: the matrix `H * Rᵀ` is `√N`
times an orthogonal matrix on the vectors with sum 0. -/
lemma sum_hmat_comp_mul (hP : StarEven P π) {a a'' : V} (ha : a ≠ 0) (ha'' : a'' ≠ 0) :
    ∑ a' ∈ E, (hmat P π a (π a') : ℝ) * hmat P π a'' (π a') =
      N * (if a = a'' then 1 else 0) - 1 := by
  rw [sum_erase_comp hP.1 (fun b => (hmat P π a b : ℝ) * hmat P π a'' b)]
  exact_mod_cast hP.2.2 a a'' ha ha''

/-! ### The twist matrix -/

/-- The twist number `τ = Σ H a (π a') * H a' (π a)` over the nonzero `a, a'`. It is the trace
of `(H * Rᵀ) ^ 2`, a count of closed walks of length 2. -/
noncomputable def twist (P π : Equiv.Perm V) : ℝ :=
  ∑ a ∈ E, ∑ a' ∈ E, (hmat P π a (π a') : ℝ) * hmat P π a' (π a)

/-- The twist matrix `(H * Rᵀ + R * Hᵀ) / 2 + J / (N - 1)` on the nonzero differences. -/
noncomputable def twistM (P π : Equiv.Perm V) : Matrix V V ℝ := fun a a' =>
  if a = 0 ∨ a' = 0 then 0 else
    ((hmat P π a (π a') : ℝ) + hmat P π a' (π a)) / 2 + 1 / (N - 1)

lemma twistM_comm (P π : Equiv.Perm V) (a a' : V) : twistM P π a a' = twistM P π a' a := by
  simp only [twistM, or_comm]
  split_ifs <;> ring

lemma twistM_isHermitian (P π : Equiv.Perm V) : (twistM P π).IsHermitian := by
  ext a a'
  simp only [conjTranspose_apply, star_trivial]
  exact twistM_comm P π a' a

/-- The rows of the twist matrix have sum 0 over `E`. -/
lemma sum_twistM_row (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) {a : V} (ha : a ≠ 0) :
    ∑ a' ∈ E, twistM P π a a' = 0 := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have e : ∀ a' ∈ E, twistM P π a a' =
      (hmat P π a (π a') : ℝ) / 2 + (hmat P π a' (π a) : ℝ) / 2 + 1 / (N - 1) := fun a' ha' => by
    simp only [twistM, ha, Finset.ne_of_mem_erase ha', or_self, ite_false]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, sum_erase_comp hP.1 (fun b => (hmat P π a b : ℝ)), sum_hmat_row hP ha,
    sum_hmat_col hP (ne_zero_of_ne hP ha), Finset.sum_const, nsmul_eq_mul, card_erase_zero]
  field_simp; ring

lemma projM_mul_twistM (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) :
    projM * twistM P π = twistM P π := by
  ext a a'
  rw [Matrix.mul_apply]
  by_cases h : a = 0 ∨ a' = 0
  · rcases h with h | h <;> simp [projM, twistM, h]
  · push Not at h
    rw [sum_eq_sum_erase (f := fun b => projM a b * twistM P π b a') (by simp [projM])]
    have e : ∀ b ∈ E, projM a b * twistM P π b a' =
        (if a = b then twistM P π b a' else 0) - twistM P π a' b / (N - 1) := fun b hb => by
      simp only [projM, h.1, Finset.ne_of_mem_erase hb, or_self, ite_false, twistM_comm P π b a']
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ a⟩), ← Finset.sum_div,
      sum_twistM_row hP hN h.2]
    ring

lemma twistM_mul_projM (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) :
    twistM P π * projM = twistM P π := by
  have ht : (twistM P π)ᵀ = twistM P π := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact (twistM_isHermitian P π).eq
  have hp : (projM : Matrix V V ℝ)ᵀ = projM := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact projM_isHermitian.eq
  have h := congrArg Matrix.transpose (projM_mul_twistM hP hN)
  rwa [Matrix.transpose_mul, ht, hp] at h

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

/-- The cross term as a double sum: `⟪h H, h ∘ π⁻¹⟫ = Σ h a * h a' * H a (π a')`. -/
lemma cross_eq (hπ : π 0 = 0) (h : V → ℝ) (h0 : h 0 = 0) :
    cross P π h = ∑ a, ∑ a', h a * h a' * (hmat P π a (π a') : ℝ) := by
  unfold cross
  rw [← Equiv.sum_comp π (fun b => img P π h b * h (π.symm b))]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  by_cases ha' : π a' = 0
  · have : a' = 0 := π.injective (ha'.trans hπ.symm)
    simp [this, h0]
  · rw [img, ite_eq_right ha', Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- The quadratic form of the twist matrix at a vector with sum 0 is the cross term. -/
lemma quad_twistM (hπ : π 0 = 0) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) :
    ∑ a, ∑ a', h a * h a' * twistM P π a a' = cross P π h := by
  have e : ∀ a a', h a * h a' * twistM P π a a' =
      h a * h a' * (hmat P π a (π a') : ℝ) / 2 + h a' * h a * (hmat P π a' (π a) : ℝ) / 2 +
        h a * h a' / (N - 1) := by
    intro a a'
    by_cases h' : a = 0 ∨ a' = 0
    · rcases h' with h' | h' <;> simp [h', h0]
    · simp only [twistM, h', ite_false]; ring
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a a' => h a' * h a * (hmat P π a' (π a) : ℝ) / 2)]
  have hJ : ∑ a, ∑ a', h a * h a' / (N - 1) = 0 := by
    simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hs]; simp
  rw [hJ, cross_eq hπ h h0]
  simp_rw [← Finset.sum_div]
  ring

/-- **The quadratic form.** The form of `twistM` at `x` is the cross term at the projection
of `x`. -/
lemma dot_twistM (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) (x : V → ℝ) :
    star x ⬝ᵥ (twistM P π *ᵥ x) = cross P π (proj x) := by
  have hT : twistM P π = projM * twistM P π * projM := by
    rw [projM_mul_twistM hP hN, twistM_mul_projM hP hN]
  have hp : (projM : Matrix V V ℝ)ᵀ = projM := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact projM_isHermitian.eq
  rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    star_trivial, ← Matrix.mulVec_transpose, hp, projM_mulVec,
    ← quad_twistM hP.1 (proj x) (proj_zero x) (sum_proj hN x)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

/-! ### Traces -/

/-- `tr T = N` on the vectors with sum 0. -/
lemma trace_twistM (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) : (twistM P π).trace = N := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_eq_sum_erase (f := fun a => twistM P π a a) (by simp [twistM])]
  have e : ∀ a ∈ E, twistM P π a a = 1 + 1 / (N - 1) := fun a ha => by
    have ha' := Finset.ne_of_mem_erase ha
    simp only [twistM, ha', or_self, ite_false, hmat_self hP ha']; ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, card_erase_zero]
  field_simp; ring

/-- `tr T ^ 2 = ((N - 1) ^ 2 + τ) / 2 - 1` on the vectors with sum 0. -/
lemma trace_twistM_mul_self (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) :
    (twistM P π * twistM P π).trace = ((N - 1) ^ 2 + twist P π) / 2 - 1 := by
  have hN1 : (N - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set A : V → V → ℝ := fun a a' => (hmat P π a (π a') : ℝ)
  -- The four sums.
  have sA : ∑ a ∈ E, ∑ a' ∈ E, A a a' = -(N - 1) := by
    have : ∀ a ∈ E, ∑ a' ∈ E, A a a' = -1 := fun a ha => by
      simp only [A]
      rw [sum_erase_comp hP.1 (fun b => (hmat P π a b : ℝ)),
        sum_hmat_row hP (Finset.ne_of_mem_erase ha)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_erase_zero]; ring
  have sB : ∑ a ∈ E, ∑ a' ∈ E, A a' a = -(N - 1) := by
    have : ∀ a ∈ E, ∑ a' ∈ E, A a' a = -1 := fun a ha =>
      sum_hmat_col hP (ne_zero_of_ne hP (Finset.ne_of_mem_erase ha))
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_erase_zero]; ring
  have sA2 : ∑ a ∈ E, ∑ a' ∈ E, A a a' ^ 2 = (N - 1) ^ 2 := by
    have : ∀ a ∈ E, ∑ a' ∈ E, A a a' ^ 2 = N - 1 := fun a ha => by
      have ha' := Finset.ne_of_mem_erase ha
      have e := hP.2.2 a a ha' ha'
      have e' : ∑ b ∈ E, (hmat P π a b : ℝ) * hmat P π a b = N - 1 := by
        rw [ite_eq_left rfl, mul_one] at e; exact_mod_cast e
      simp only [A]
      rw [sum_erase_comp hP.1 (fun b => (hmat P π a b : ℝ) ^ 2), ← e']
      exact Finset.sum_congr rfl fun b _ => sq _
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_erase_zero]; ring
  have sB2 : ∑ a ∈ E, ∑ a' ∈ E, A a' a ^ 2 = (N - 1) ^ 2 := by
    rw [Finset.sum_comm]; exact sA2
  -- Expand the trace.
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_sum_eq_erase _ (fun a b h => by rcases h with h | h <;> simp [twistM, h])]
  have e : ∀ a ∈ E, ∀ a' ∈ E, twistM P π a a' * twistM P π a' a =
      (A a a' ^ 2 + A a' a ^ 2 + 2 * (A a a' * A a' a)) / 4 + A a a' / (N - 1) +
        A a' a / (N - 1) + 1 / (N - 1) ^ 2 := fun a ha a' ha' => by
    rw [← twistM_comm P π a a']
    simp only [twistM, A, Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase ha', or_self,
      ite_false]
    field_simp; ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (e a ha)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, card_erase_zero,
    nsmul_eq_mul]
  rw [Finset.sum_div, Finset.sum_div]
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  rw [sA2, sB2, sA, sB]
  unfold twist
  field_simp
  ring

/-! ### The two bounds and the ladder -/

/-- The cross term is at least `-√N * ‖h‖ ^ 2`, by the Cauchy–Schwarz inequality. -/
lemma neg_le_cross (hP : StarEven P π) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) :
    -(Real.sqrt N * ∑ a, h a ^ 2) ≤ cross P π h := by
  have hpos := card_pos (G := V)
  have hS : 0 ≤ ∑ a, h a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (img P π h) (fun b => -h (π.symm b))
  simp_rw [neg_sq] at hcs
  rw [sum_sq_img hP h h0 hs, Equiv.sum_comp π.symm (fun a => h a ^ 2), Real.sqrt_mul hpos.le,
    mul_assoc, Real.mul_self_sqrt hS] at hcs
  have e : ∑ b, img P π h b * -h (π.symm b) = -cross P π h := by
    unfold cross; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  linarith

/-- If one step contracts by `c`, then `4 * cross ≤ (N ^ 2 * c - N - 4) * ‖h‖ ^ 2`. -/
lemma cross_le (hP : StarEven P π) {c : ℝ} (hc : Contracts P c) (h : V → ℝ) (h0 : h 0 = 0)
    (hs : ∑ a, h a = 0) :
    cross P π h ≤ (N ^ 2 * c - N - 4) / 4 * ∑ a, h a ^ 2 := by
  have hform := sum_sq_step hP h h0 hs
  have hstep := hc h h0 hs
  have hpos := card_pos (G := V)
  unfold cross
  nlinarith

/-- The fast side: `T + √N * projM` is positive semidefinite. -/
lemma fast_posSemidef (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) :
    (twistM P π + Real.sqrt N • projM).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (twistM_isHermitian P π).add (projM_isHermitian.smul (IsSelfAdjoint.all _))
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dot_projM hN,
      dot_twistM hP hN, smul_eq_mul]
    have := neg_le_cross hP (proj x) (proj_zero x) (sum_proj hN x)
    linarith

/-- The slow side: if one step contracts by `c`, then `γ * projM - T` is positive semidefinite,
with `γ = (N ^ 2 * c - N - 4) / 4`. -/
lemma slow_twist_posSemidef (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) {c : ℝ}
    (hc : Contracts P c) :
    (((N ^ 2 * c - N - 4) / 4) • projM - twistM P π).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (projM_isHermitian.smul (IsSelfAdjoint.all _)).sub (twistM_isHermitian P π)
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dot_projM hN,
      dot_twistM hP hN, smul_eq_mul]
    have := cross_le hP hc (proj x) (proj_zero x) (sum_proj hN x)
    linarith

/-- The projection keeps a vector with sum 0 and the value 0 at 0. -/
lemma proj_eq_self (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) : proj h = h := by
  ext y
  by_cases hy : y = 0
  · simp [proj, hy, h0]
  · rw [proj, ite_eq_right hy, ← sum_eq_sum_erase h0, hs, zero_div, sub_zero]

/-- **The exact formula as a matrix inequality.** Assume condition (★ₑ) and `N ≥ 2`. One step
contracts by `c` if and only if `γ * projM - T` is positive semidefinite, with
`γ = (N ^ 2 * c - N - 4) / 4`. So `N ^ 2 * σ ^ 2 = N + 4 + 4 * λ`, where `λ` is the largest
eigenvalue of `T` on the vectors with sum 0. -/
theorem contracts_iff_twist (hP : StarEven P π) (hN : 2 ≤ Fintype.card V) (c : ℝ) :
    Contracts P c ↔ (((N ^ 2 * c - N - 4) / 4) • projM - twistM P π).PosSemidef := by
  refine ⟨slow_twist_posSemidef hP hN, fun hpsd h h0 hs => ?_⟩
  have hq := hpsd.dotProduct_mulVec_nonneg h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dot_projM hN,
    dot_twistM hP hN, smul_eq_mul, proj_eq_self h h0 hs] at hq
  have hform := sum_sq_step hP h h0 hs
  have hpos := card_pos (G := V)
  unfold cross at hq
  have : N ^ 2 * ∑ b, (∑ a, h a * kernel P a b) ^ 2 ≤ N ^ 2 * (c * ∑ a, h a ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- **The ladder.** Assume condition (★ₑ), `N ≥ 3`, and that one step contracts by `c`. Put
`γ = (N ^ 2 * c - N - 4) / 4`. Then for each matrix `Z`,
`0 ≤ tr ((T + √N) * Zᴴ * (γ - T) * Z)`. With `Z = q(T)` for a polynomial `q`, this is
`Σ (t + √N) * (γ - t) * q(t) ^ 2 ≥ 0` over the spectrum of `T`, a statement about the traces of
the powers of `T`. -/
theorem ladder (hP : StarEven P π) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c)
    (Z : Matrix V V ℝ) :
    0 ≤ ((twistM P π + Real.sqrt N • projM) *
      (Zᴴ * (((N ^ 2 * c - N - 4) / 4) • projM - twistM P π) * Z)).trace :=
  trace_mul_nonneg (fast_posSemidef hP (by omega))
    ((slow_twist_posSemidef hP (by omega) hc).conjTranspose_mul_mul_same Z)

/-- **The first rung.** Assume condition (★ₑ), `N ≥ 3`, and that one step contracts by `c`.
Then `((N - 1) ^ 2 + τ) / 2 - 1 + N * √N ≤ (N ^ 2 * c - N - 4) / 4 * (N + √N * (N - 2))`. -/
theorem rung (hP : StarEven P π) (hN : 3 ≤ Fintype.card V) {c : ℝ} (hc : Contracts P c) :
    ((N - 1) ^ 2 + twist P π) / 2 - 1 + N * Real.sqrt N ≤
      (N ^ 2 * c - N - 4) / 4 * (N + Real.sqrt N * (N - 2)) := by
  have hN2 : 2 ≤ Fintype.card V := by omega
  have h := ladder hP hN hc 1
  set γ := (N ^ 2 * c - N - 4) / 4
  have hexp : ((twistM P π + Real.sqrt N • projM) * (1ᴴ * (γ • projM - twistM P π) * 1)).trace =
      γ * (twistM P π * projM).trace - (twistM P π * twistM P π).trace
        + Real.sqrt N * γ * (projM * projM : Matrix V V ℝ).trace
        - Real.sqrt N * (projM * twistM P π).trace := by
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hexp, twistM_mul_projM hP hN2, projM_mul_twistM hP hN2, trace_projM_projM hN2,
    trace_twistM hP hN2, trace_twistM_mul_self hP hN2] at h
  nlinarith

/-- **The first rung, explicit form.** Assume condition (★ₑ), `N ≥ 4`, and that one step
contracts by `c`. If `τ ≥ -K * N * √N` with `K ≥ 0`, then `N ^ 2 * c ≥ N + 2 * √N + 4 - 2 * K`.
For `K ≤ 3 / 2` this gives `N * σ ≥ √N + 1`. -/
theorem rung_of_twist (hP : StarEven P π) (hN : 4 ≤ Fintype.card V) {c K : ℝ}
    (hc : Contracts P c) (hK : 0 ≤ K) (hτ : -(K * (N * Real.sqrt N)) ≤ twist P π) :
    N + 2 * Real.sqrt N + 4 - 2 * K ≤ N ^ 2 * c := by
  have h := rung hP (by omega) hc
  set s := Real.sqrt N with hsdef
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hs2 : s ^ 2 = N := Real.sq_sqrt (by linarith)
  have hs : 2 ≤ s := by
    rw [hsdef, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN4
  set γ := (N ^ 2 * c - N - 4) / 4
  have hden : 0 < N + s * (N - 2) := by nlinarith
  have key : (s - K) / 2 * (N + s * (N - 2)) ≤ γ * (N + s * (N - 2)) := by
    have hp : 0 ≤ s ^ 3 - 1 + K * s * (s - 2) := by
      have : 0 ≤ K * s * (s - 2) := mul_nonneg (mul_nonneg hK (by linarith)) (by linarith)
      nlinarith
    have expand : ((N - 1) ^ 2 + twist P π) / 2 - 1 + N * s - (s - K) / 2 * (N + s * (N - 2)) =
        (s ^ 3 - 1 + K * s * (s - 2)) / 2 + (twist P π + K * (N * s)) / 2 := by
      rw [← hs2]; ring
    linarith
  have := le_of_mul_le_mul_right key hden
  simp only [γ] at this
  linarith

end StarEven

end KeyAlternating
