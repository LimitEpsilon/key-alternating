import KeyAlternating.Gap

/-!
# Condition (★ₑ): a flat part and one entry 4 in each row

Condition (★) says that the difference table on the nonzero differences is `J + H`, with a
`±1` matrix `H` that satisfies `H * Hᵀ = N * I - J`. In even dimension no permutation satisfies
condition (★) (`EvenDim.lean`). Condition (★ₑ) adds a permutation matrix `R`: the table is
`J + H + 2 * R`, with the same identity for `H`. This file shows that condition (★ₑ) gives
`N * σ ≤ √N + 2`. It also gives an exact formula for one step, and a test for equality.

## Main definitions

* `hmat`: the matrix `H = D - J - 2 * R` for a permutation `π` of the differences.
* `StarEven`: condition (★ₑ) for the permutation `P` and the permutation `π`.

## Main results

* `StarEven.sum_sq_step`: the exact formula
  `N ^ 2 * ‖h M‖ ^ 2 = (N + 4) * ‖h‖ ^ 2 + 4 * ⟪h H, h ∘ π⁻¹⟫` for each `h` with sum 0.
* `StarEven.contracts`: the one-step factor is at most `((√N + 2) / N) ^ 2`.
* `StarEven.le_of_aligned`: if a vector `h` with sum 0 satisfies `h H = √N * (h ∘ π⁻¹)`, then the
  one-step factor is exactly `((√N + 2) / N) ^ 2`.
* `StarEven.optimal_iff`: the one-step factor is exactly `((√N + 2) / N) ^ 2` if and only if some
  nonzero vector with sum 0 is aligned. Otherwise it is strictly smaller.
* `StarEven.le_of_contracts`: the one-step factor is at least `(N + 4 + 4 * N / (N - 2)) / N ^ 2`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

local notation "N" => (Fintype.card V : ℝ)

/-- The matrix `H = D - J - 2 * R`, with `R a b = [b = π a]`. -/
def hmat (P π : Equiv.Perm V) (a b : V) : ℤ :=
  (ddt P a b : ℤ) - 1 - 2 * (if b = π a then 1 else 0)

/-- **Condition (★ₑ).** The permutation `π` fixes 0. Each nonzero row has the entry 4 at the
column `π a`. The rows of `H` on the nonzero differences satisfy `H * Hᵀ = N * I - J`. -/
def StarEven (P π : Equiv.Perm V) : Prop :=
  π 0 = 0 ∧ (∀ a, a ≠ 0 → ddt P a (π a) = 4) ∧
    ∀ a a', a ≠ 0 → a' ≠ 0 →
      ∑ b ∈ univ.erase 0, hmat P π a b * hmat P π a' b =
        (Fintype.card V : ℤ) * (if a = a' then 1 else 0) - 1

namespace StarEven

variable {P π : Equiv.Perm V}

/-- The image `h H` of a vector `h` on the nonzero differences. Its value at 0 is 0. -/
noncomputable def img (P π : Equiv.Perm V) (h : V → ℝ) (b : V) : ℝ :=
  if b = 0 then 0 else ∑ a, h a * (hmat P π a b : ℝ)

/-- One step, multiplied by `N`, is `h H + 2 * (h ∘ π⁻¹)`. -/
lemma step_eq (hP : StarEven P π) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) (b : V) :
    N * ∑ a, h a * kernel P a b = img P π h b + 2 * h (π.symm b) := by
  have hπ : π.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hP.1]
  by_cases hb : b = 0
  · subst hb
    have : ∀ a, h a * kernel P a 0 = 0 := by
      intro a
      by_cases ha : a = 0
      · rw [ha, h0, zero_mul]
      · rw [kernel_zero_right P ha, mul_zero]
    simp [this, img, hπ, h0]
  · -- The table entry is `H a b + 1 + 2 * [b = π a]`.
    have hterm : ∀ a, N * (h a * kernel P a b) =
        h a * (hmat P π a b : ℝ) + h a + 2 * (if a = π.symm b then h a else 0) := by
      intro a
      have hpos := card_pos (G := V)
      rw [kernel_eq, mul_comm N, mul_assoc, div_mul_cancel₀ _ hpos.ne']
      have hd : (ddt P a b : ℝ) =
          (hmat P π a b : ℝ) + 1 + 2 * (if b = π a then 1 else 0) := by
        simp only [hmat]; push_cast; ring
      have hiff : b = π a ↔ a = π.symm b := by rw [Equiv.eq_symm_apply, eq_comm]
      rw [hd]
      by_cases h1 : a = π.symm b
      · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]; ring
      · rw [ite_eq_right (mt hiff.mp h1), ite_eq_right h1]; ring
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), hs]
    simp [img, hb]

/-- The image `h H` multiplies the squared norm of a vector with sum 0 by `N`. -/
lemma sum_sq_img (hP : StarEven P π) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) :
    ∑ b, img P π h b ^ 2 = N * ∑ a, h a ^ 2 := by
  -- The inner products of the rows of `H`, with the terms at 0 removed by `h 0 = 0`.
  have hrow : ∀ a a', h a * h a' * ∑ b ∈ univ.erase 0, (hmat P π a b : ℝ) * hmat P π a' b =
      N * (if a = a' then h a * h a' else 0) - h a * h a' := by
    intro a a'
    by_cases ha : a = 0
    · simp [ha, h0]
    by_cases ha' : a' = 0
    · simp [ha', h0]
    have e := hP.2.2 a a' ha ha'
    have e' : ∑ b ∈ univ.erase 0, (hmat P π a b : ℝ) * hmat P π a' b =
        N * (if a = a' then 1 else 0) - 1 := by exact_mod_cast e
    rw [e']
    split_ifs <;> ring
  have hexp : ∑ b, img P π h b ^ 2 = ∑ a, ∑ a', h a * h a' *
      ∑ b ∈ univ.erase 0, (hmat P π a b : ℝ) * hmat P π a' b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [img, ite_true, zero_pow two_ne_zero, zero_add]
    rw [Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hb)]]
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hexp]
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, hs, mul_zero, Finset.sum_const_zero, sub_zero, sq]

/-- **Exact formula.** For `h` with sum 0,
`N ^ 2 * ‖h M‖ ^ 2 = (N + 4) * ‖h‖ ^ 2 + 4 * ⟪h H, h ∘ π⁻¹⟫`. -/
theorem sum_sq_step (hP : StarEven P π) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) :
    N ^ 2 * ∑ b, (∑ a, h a * kernel P a b) ^ 2 =
      (N + 4) * ∑ a, h a ^ 2 + 4 * ∑ b, img P π h b * h (π.symm b) := by
  have hy : ∑ b, h (π.symm b) ^ 2 = ∑ a, h a ^ 2 :=
    Equiv.sum_comp π.symm (fun a => h a ^ 2)
  have e : ∀ b, N ^ 2 * (∑ a, h a * kernel P a b) ^ 2 =
      img P π h b ^ 2 + 4 * (img P π h b * h (π.symm b)) + 4 * h (π.symm b) ^ 2 := by
    intro b
    rw [show N ^ 2 * (∑ a, h a * kernel P a b) ^ 2 = (N * ∑ a, h a * kernel P a b) ^ 2 by ring,
      step_eq hP h h0 hs b]
    ring
  rw [Finset.mul_sum]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy,
    sum_sq_img hP h h0 hs]
  ring

/-- **Upper bound.** Condition (★ₑ) gives a one-step factor of at most `((√N + 2) / N) ^ 2`. -/
theorem contracts (hP : StarEven P π) : Contracts P (((Real.sqrt N + 2) / N) ^ 2) := by
  intro h h0 hs
  have hpos := card_pos (G := V)
  set S := ∑ a, h a ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  -- Cauchy–Schwarz bounds the cross term by `√N * S`.
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (img P π h) (fun b => h (π.symm b))
  rw [sum_sq_img hP h h0 hs, Equiv.sum_comp π.symm (fun a => h a ^ 2),
    Real.sqrt_mul hpos.le, mul_assoc, Real.mul_self_sqrt hS] at hcs
  have hform := sum_sq_step hP h h0 hs
  have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hpos.le
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg N]

/-- **Equality.** Let `h` be a nonzero vector with sum 0 that satisfies `h H = √N * (h ∘ π⁻¹)` on
the nonzero differences. Then each one-step factor is at least `((√N + 2) / N) ^ 2`. -/
theorem le_of_aligned (hP : StarEven P π) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0)
    (hne : ∃ a, h a ≠ 0)
    (hal : ∀ b, b ≠ 0 → ∑ a, h a * (hmat P π a b : ℝ) = Real.sqrt N * h (π.symm b))
    {c : ℝ} (hc : Contracts P c) : ((Real.sqrt N + 2) / N) ^ 2 ≤ c := by
  have hpos := card_pos (G := V)
  have hπ : π.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hP.1]
  set S := ∑ a, h a ^ 2
  have hSpos : 0 < S := by
    obtain ⟨a, ha⟩ := hne
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (f := fun a => h a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a))
  have hcross : ∑ b, img P π h b * h (π.symm b) = Real.sqrt N * S := by
    rw [show S = ∑ b, h (π.symm b) ^ 2 from (Equiv.sum_comp π.symm (fun a => h a ^ 2)).symm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · simp [img, hb, hπ, h0]
    · rw [img, ite_eq_right hb, hal b hb]; ring
  have hform := sum_sq_step hP h h0 hs
  rw [hcross] at hform
  have hstep := hc h h0 hs
  have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hpos.le
  have heq : ∑ b, (∑ a, h a * kernel P a b) ^ 2 = ((Real.sqrt N + 2) / N) ^ 2 * S := by
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    nlinarith
  rw [heq] at hstep
  exact le_of_mul_le_mul_right hstep hSpos

/-- **Lower bound.** Condition (★ₑ) gives a one-step factor of at least
`(N + 4 + 4 * N / (N - 2)) / N ^ 2`, for `N ≥ 3`. The proof uses only the entry 4 in a row
(`le_of_ddt_four`), so the bound holds for each permutation that is not APN. -/
theorem le_of_contracts (hP : StarEven P π) (hN : 3 ≤ Fintype.card V) {c : ℝ}
    (hc : Contracts P c) : (N + 4 + 4 * N / (N - 2)) / N ^ 2 ≤ c := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  exact le_of_ddt_four P hN hc ha (b := π a) (by rw [hP.2.1 a ha])

/-- The cross term `⟪h H, h ∘ π⁻¹⟫` of the exact formula. -/
noncomputable def cross (P π : Equiv.Perm V) (h : V → ℝ) : ℝ :=
  ∑ b, img P π h b * h (π.symm b)

/-- The distance from alignment: `‖h H - √N * (h ∘ π⁻¹)‖ ^ 2 = 2 * √N * (√N * ‖h‖ ^ 2 - cross)`.
So `cross ≤ √N * ‖h‖ ^ 2`, with equality exactly for an aligned `h`. -/
lemma sum_sq_align (hP : StarEven P π) (h : V → ℝ) (h0 : h 0 = 0) (hs : ∑ a, h a = 0) :
    ∑ b, (img P π h b - Real.sqrt N * h (π.symm b)) ^ 2 =
      2 * Real.sqrt N * (Real.sqrt N * ∑ a, h a ^ 2 - cross P π h) := by
  have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (card_pos (G := V)).le
  have e : ∀ b, (img P π h b - Real.sqrt N * h (π.symm b)) ^ 2 = img P π h b ^ 2
      - 2 * Real.sqrt N * (img P π h b * h (π.symm b)) + N * h (π.symm b) ^ 2 := by
    intro b; linear_combination (h (π.symm b) ^ 2) * hN
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_sq_img hP h h0 hs, Equiv.sum_comp π.symm (fun a => h a ^ 2), cross]
  linear_combination (-2 * ∑ a, h a ^ 2) * hN

/-- The image `h H` scales with `h`. -/
lemma img_mul (h : V → ℝ) (r : ℝ) (b : V) :
    img P π (fun a => r * h a) b = r * img P π h b := by
  unfold img
  split_ifs
  · ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

/-- **Optimality within condition (★ₑ).** Let `N ≥ 3` and assume condition (★ₑ). The one-step
factor is exactly `((√N + 2) / N) ^ 2` if and only if some vector is aligned. An aligned vector
is a nonzero `h` with sum 0 and `h H = √N * (h ∘ π⁻¹)` on the nonzero differences. Without an
aligned vector, the one-step factor is strictly smaller. -/
theorem optimal_iff (hP : StarEven P π) (hN : 3 ≤ Fintype.card V) :
    (∀ c, Contracts P c → ((Real.sqrt N + 2) / N) ^ 2 ≤ c) ↔
      ∃ h : V → ℝ, h 0 = 0 ∧ ∑ a, h a = 0 ∧ (∃ a, h a ≠ 0) ∧
        ∀ b, b ≠ 0 → ∑ a, h a * (hmat P π a b : ℝ) = Real.sqrt N * h (π.symm b) := by
  constructor
  swap
  · rintro ⟨h, h0, hs, hne, hal⟩ c hc
    exact le_of_aligned hP h h0 hs hne hal hc
  intro hopt
  by_contra hno
  push Not at hno
  have hpos := card_pos (G := V)
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hpos.le
  have hπ : π.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hP.1]
  -- ⟨1⟩1. The cross term has a maximum `M` on the unit sphere of the vectors with sum 0.
  set K : Set (V → ℝ) := {h | h 0 = 0 ∧ ∑ a, h a = 0 ∧ ∑ a, h a ^ 2 = 1}
  have himg : ∀ b : V, Continuous fun h : V → ℝ => img P π h b := by
    intro b
    show Continuous fun h : V → ℝ => if b = 0 then (0 : ℝ) else ∑ a, h a * (hmat P π a b : ℝ)
    split_ifs
    · exact continuous_const
    · exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
  have hcont : Continuous (cross P π) :=
    continuous_finsetSum _ fun b _ => (himg b).mul (continuous_apply _)
  have hclosed : IsClosed K := by
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const))
    · exact continuous_finsetSum _ fun a _ => continuous_apply a
    · exact continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun h hh => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    calc h a * h a = h a ^ 2 := by ring
      _ ≤ ∑ a, h a ^ 2 := Finset.single_le_sum (f := fun a => h a ^ 2)
          (fun a _ => sq_nonneg _) (Finset.mem_univ a)
      _ = 1 := hh.2.2
  have hne : K.Nonempty := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha⟩ := exists_ne (0 : V)
    have : 2 < Fintype.card V := by omega
    obtain ⟨b, hb0, hba⟩ : ∃ b : V, b ≠ 0 ∧ b ≠ a := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ : Finset V) ⊆ {0, a} := fun x _ => by
        by_cases hx : x = 0
        · simp [hx]
        · simp [hcon x hx]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      have := Finset.card_le_two (a := (0 : V)) (b := a)
      omega
    set r := 1 / Real.sqrt 2
    have hr : r ^ 2 = 1 / 2 := by
      simp only [r, div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    refine ⟨fun y => r * (if y = a then 1 else 0) - r * (if y = b then 1 else 0), ?_, ?_, ?_⟩
    · simp [Ne.symm ha, Ne.symm hb0]
    · simp [Finset.sum_sub_distrib]
    · have e : ∀ y : V, (r * (if y = a then 1 else 0) - r * (if y = b then 1 else 0)) ^ 2 =
          r ^ 2 * (if y = a then 1 else 0) + r ^ 2 * (if y = b then 1 else 0) := by
        intro y
        by_cases hya : y = a
        · subst hya; simp [Ne.symm hba]
        · by_cases hyb : y = b
          · subst hyb; simp [hya]
          · simp [hya, hyb]
      simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, hr]
      norm_num
  obtain ⟨f, hfK, hmax⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMaxOn hne hcont.continuousOn
  obtain ⟨f0, fs, f1⟩ := hfK
  set M := cross P π f
  -- ⟨1⟩2. `M < √N`, because `f` is not aligned.
  have hM : M < Real.sqrt N := by
    have hfne : ∃ a, f a ≠ 0 := by
      by_contra hz
      push Not at hz
      simp [hz] at f1
    obtain ⟨b, hb, hbad⟩ := hno f f0 fs hfne
    have hpos' : 0 < ∑ b, (img P π f b - Real.sqrt N * f (π.symm b)) ^ 2 := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun b =>
        (img P π f b - Real.sqrt N * f (π.symm b)) ^ 2) (fun b _ => sq_nonneg _)
        (Finset.mem_univ b))
      have : img P π f b - Real.sqrt N * f (π.symm b) ≠ 0 := by
        rw [img, ite_eq_right hb, sub_ne_zero]; exact hbad
      positivity
    rw [sum_sq_align hP f f0 fs, f1, mul_one] at hpos'
    have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hpos
    nlinarith
  -- ⟨1⟩3. The cross term is at most `M * ‖h‖ ^ 2` for each `h` with sum 0.
  have hbound : ∀ h : V → ℝ, h 0 = 0 → ∑ a, h a = 0 → cross P π h ≤ M * ∑ a, h a ^ 2 := by
    intro h h0 hs
    set S := ∑ a, h a ^ 2
    by_cases hS : S = 0
    · have hz : ∀ a, h a = 0 := fun a => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (h a))).mp hS a
          (Finset.mem_univ a)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have : cross P π h = 0 := by
        unfold cross
        exact Finset.sum_eq_zero fun b _ => by rw [hz, mul_zero]
      rw [this, hS, mul_zero]
    · have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hS)
      set r := 1 / Real.sqrt S
      have hr : r ^ 2 * S = 1 := by
        simp only [r, div_pow, one_pow, Real.sq_sqrt hSpos.le]; field_simp
      set g : V → ℝ := fun a => r * h a
      have hgK : g ∈ K := by
        refine ⟨by simp [g, h0], by simp [g, ← Finset.mul_sum, hs], ?_⟩
        simp only [g, mul_pow, ← Finset.mul_sum]; exact hr
      have hg := hmax hgK
      have hcg : cross P π g = r ^ 2 * cross P π h := by
        unfold cross
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [g]; rw [img_mul]; ring
      simp only [Set.mem_ofPred_eq] at hg
      change cross P π g ≤ M at hg
      rw [hcg] at hg
      have : cross P π h = r ^ 2 * cross P π h * S := by rw [mul_comm (r ^ 2), mul_assoc, hr,
        mul_one]
      nlinarith
  -- ⟨1⟩4. So one step contracts by `(N + 4 + 4 * M) / N ^ 2 < ((√N + 2) / N) ^ 2`.
  have hc : Contracts P ((N + 4 + 4 * M) / N ^ 2) := by
    intro h h0 hs
    have hform := sum_sq_step hP h h0 hs
    have hb := hbound h h0 hs
    unfold cross at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have := hopt _ hc
  rw [div_pow, div_le_div_iff_of_pos_right (by positivity)] at this
  nlinarith [Real.sqrt_nonneg N]

end StarEven

end KeyAlternating
