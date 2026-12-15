import KeyAlternating.Equality

/-!
# The decay rate of the difference chain

The operator norm for the infinity norm gives twice the largest statistical distance.
Gelfand's formula gives the decay rate from these distances.
-/

open Finset Filter Topology
set_option linter.unusedSectionVars false
open scoped Matrix.Norms.Operator

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The centered kernel has a zero row and column at the difference 0. -/
noncomputable def centered (P : Equiv.Perm V) : Matrix V V ℂ :=
  Matrix.of fun a b => if a = 0 then 0 else ↑(kernel P a b - unifNZ V b : ℝ)

/-- The spectral radius of the centered kernel. -/
noncomputable def rate (P : Equiv.Perm V) : ℝ := (spectralRadius ℂ (centered P)).toReal

/-- The largest statistical distance after `k` steps from a nonzero input difference. -/
noncomputable def worst (P : Equiv.Perm V) (k : ℕ) : ℝ :=
  (univ.sup fun a => if a = 0 then 0 else
    (tv (diffLaw P k a) (unifNZ V)).toNNReal : NNReal)

lemma tv_nonneg (p q : V → ℝ) : 0 ≤ tv p q := by unfold tv; positivity

lemma tv_le_worst (P : Equiv.Perm V) (k : ℕ) {a : V} (ha : a ≠ 0) :
    tv (diffLaw P k a) (unifNZ V) ≤ worst P k := by
  unfold worst
  have h := le_sup (f := fun x => if x = 0 then 0 else
    (tv (diffLaw P k x) (unifNZ V)).toNNReal) (mem_univ a)
  rw [ite_eq_right ha] at h
  exact (Real.toNNReal_le_iff_le_coe).mp h

lemma worst_le (P : Equiv.Perm V) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a, a ≠ 0 → tv (diffLaw P k a) (unifNZ V) ≤ t) : worst P k ≤ t := by
  unfold worst
  rw [← Real.le_toNNReal_iff_coe_le ht, Finset.sup_le_iff]
  intro a _
  split_ifs with ha
  · exact zero_le
  · exact Real.toNNReal_mono (h a ha)

variable [Module (ZMod 2) V]
local notation "N" => (Fintype.card V : ℝ)

/-- Each positive power of the centered kernel gives the error in the difference distribution. -/
theorem centered_pow (P : Equiv.Perm V) {k : ℕ} (hk : 0 < k) (a b : V) :
    (centered P ^ k) a b = if a = 0 then 0 else ↑(diffLaw P k a b - unifNZ V b : ℝ) := by
  induction k, hk using Nat.le_induction generalizing b with
  | base => simp [centered, diffLaw, ite_mul]
  | succ k hk ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    by_cases ha : a = 0
    · simp [ha]
    have hN : 1 < N := by
      exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
    have term (x : V) :
        (↑(diffLaw P k a x - unifNZ V x : ℝ) : ℂ) * centered P x b =
        ↑((diffLaw P k a x - unifNZ V x) * (kernel P x b - unifNZ V b) : ℝ) := by
      by_cases hx : x = 0
      · simp [hx, diffLaw_zero_of_ne P k ha, unifNZ]
      · simp [centered, hx]
    simp only [ha, ite_false, term, ← Complex.ofReal_sum]
    simp only [mul_sub, sub_mul, sum_sub_distrib, unifNZ_stationary, ← sum_mul,
      sum_diffLaw, sum_uniform hN, diffLaw, one_mul, sub_self, sub_zero]

/-- The induced infinity norm gives twice the largest statistical distance. -/
theorem norm_centered_pow (P : Equiv.Perm V) {k : ℕ} (hk : 0 < k) :
    ‖centered P ^ k‖ = 2 * worst P k := by
  have row (a : V) : ∑ b, ‖(centered P ^ k) a b‖₊ =
      2 * (if a = 0 then 0 else (tv (diffLaw P k a) (unifNZ V)).toNNReal) := by
    apply NNReal.eq
    by_cases ha : a = 0
    · simp [centered_pow P hk, ha]
    · simp only [centered_pow P hk, ha, ite_false, NNReal.coe_sum, coe_nnNorm,
        Complex.norm_real, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (tv_nonneg _ _)]
      unfold tv
      ring
  rw [Matrix.linfty_opNorm_def]
  simp_rw [row]
  unfold worst
  rw [← NNReal.coe_ofNat (n := 2), ← NNReal.coe_mul]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    exact mul_le_mul_of_nonneg_left (le_sup (f := fun b : V =>
      if b = 0 then 0 else (tv (diffLaw P k b) (unifNZ V)).toNNReal) ha) zero_le
  · obtain ⟨a, ha, e⟩ := exists_mem_eq_sup univ univ_nonempty (fun a : V =>
      if a = 0 then 0 else (tv (diffLaw P k a) (unifNZ V)).toNNReal)
    rw [e]
    exact le_sup (f := fun a : V =>
      2 * if a = 0 then 0 else (tv (diffLaw P k a) (unifNZ V)).toNNReal) ha

/-- At fixed group size the roots of the largest errors tend to the decay rate. -/
theorem worst_root_tendsto (P : Equiv.Perm V) :
    Tendsto (fun k : ℕ => worst P k ^ (1 / (k : ℝ))) atTop (𝓝 (rate P)) := by
  have hfin := (spectralRadius_le_nnNorm (𝕜 := ℂ) (centered P)).trans_lt ENNReal.coe_lt_top
  have h := (ENNReal.tendsto_toReal hfin.ne).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (centered P))
  have hc : Tendsto (fun k : ℕ => (2 : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := 1))
      (Or.inl (by norm_num))
  rw [← div_one (rate P)]
  refine (h.div hc one_ne_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Pi.div_apply, Function.comp_apply, norm_centered_pow P hk]
  have hw : 0 ≤ worst P k := NNReal.coe_nonneg _
  rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by norm_num) hw, mul_div_cancel_left₀ _ (by positivity)]

/-- The roots of a positive constant times a geometric sequence tend to its ratio. -/
lemma geometric_root {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q) :
    Tendsto (fun k : ℕ => (A * q ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 q) := by
  have hc : Tendsto (fun k : ℕ => A ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := A)).rpow
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := 1))
      (Or.inl hA.ne')
  rw [← one_mul q]
  have h := hc.mul (tendsto_const_nhds (x := q))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [one_mul]
  rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_natCast_mul hq,
    mul_one_div_cancel (by positivity), Real.rpow_one]

/-- A geometric upper bound on each statistical distance bounds the decay rate. -/
theorem rate_le (P : Equiv.Perm V) {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q)
    (h : ∀ k : ℕ, 0 < k → ∀ a, a ≠ 0 → tv (diffLaw P k a) (unifNZ V) ≤ A * q ^ k) :
    rate P ≤ q := by
  refine le_of_tendsto_of_tendsto (worst_root_tendsto P) (geometric_root hA hq) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact Real.rpow_le_rpow (NNReal.coe_nonneg _) (worst_le P k (by positivity) (h k hk))
    (by positivity)

/-- A geometric lower bound from 1 input difference bounds the decay rate from below. -/
theorem le_rate (P : Equiv.Perm V) {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q) {a : V} (ha : a ≠ 0)
    (h : ∀ k : ℕ, A * q ^ k ≤ tv (diffLaw P k a) (unifNZ V)) :
    q ≤ rate P := by
  refine le_of_tendsto_of_tendsto (geometric_root hA hq) (worst_root_tendsto P) ?_
  exact Eventually.of_forall fun k =>
    Real.rpow_le_rpow (by positivity) ((h k).trans (tv_le_worst P k ha)) (by positivity)

/-- A one-step bound gives an upper bound on the excess after each step. -/
theorem contracts_excess (P : Equiv.Perm V) {c : ℝ} (hc : Contracts P c) (hc0 : 0 ≤ c)
    (k : ℕ) {a : V} (ha : a ≠ 0) :
    (N - 1) * coll (diffLaw P k a) - 1 ≤ (N - 2) * c ^ k := by
  have hN : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
  have ht : 0 < N - 1 := by linarith
  induction k with
  | zero =>
    have : coll (diffLaw P 0 a) = 1 := by
      simp [coll, diffLaw, apply_ite (· ^ 2 : ℝ → ℝ)]
    rw [this, pow_zero]
    linarith
  | succ k ih =>
    have h := hc (fun b => diffLaw P k a b - unifNZ V b)
      (by simp [diffLaw_zero_of_ne P k ha, unifNZ])
      (by rw [sum_sub_distrib, sum_diffLaw, sum_uniform hN, sub_self])
    simp only [sub_mul, sum_sub_distrib, unifNZ_stationary] at h
    change ∑ b, (diffLaw P (k+1) a b - unifNZ V b) ^ 2 ≤ _ at h
    rw [sum_sq_sub_unifNZ _ (diffLaw_zero_of_ne P (k+1) ha) (sum_diffLaw P _ a) hN,
      sum_sq_sub_unifNZ _ (diffLaw_zero_of_ne P k ha) (sum_diffLaw P _ a) hN] at h
    have e := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_sub, mul_one_div_cancel ht.ne', mul_left_comm, mul_sub,
      mul_one_div_cancel ht.ne'] at e
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih hc0]

end KeyAlternating
