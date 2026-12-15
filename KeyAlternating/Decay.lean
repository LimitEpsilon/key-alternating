import KeyAlternating.Radius

/-!
# Cancellation over a fixed number of steps

This file bounds the decay rate from estimates on a recurrence.
The leading map acts on 2 coordinates in even dimension and 6 in odd dimension.
-/

namespace KeyAlternating.Fast

/-- The leading map in even dimension. -/
def evenMap (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-z 0 - z 1, z 0 + z 1]

/-- The leading map in odd dimension. -/
noncomputable def oddMap (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-z 0 - (z 1 + z 2 + z 3) / 2,
    z 0 + z 2 + z 3 - z 5, z 0 + z 2 + z 3 - z 5, z 0 + z 1 + z 5,
    (z 2 + z 3) / 4 - z 5 / 2, z 4]

theorem even_cancel (z : Fin 2 → ℝ) : evenMap^[2] z = 0 := by
  funext i
  fin_cases i <;> norm_num [Function.iterate_succ_apply', evenMap]; ring

theorem odd_cancel (z : Fin 6 → ℝ) : oddMap^[5] z = 0 := by
  have h : oddMap^[4] z =
      let t := (2 * z 0 + z 2 + z 3) / 8
      ![-t, 0, 0, 2*t, 0, t] := by
    funext i
    fin_cases i <;> norm_num [Function.iterate_succ_apply', oddMap] <;> ring
  rw [Function.iterate_succ_apply', h]
  funext i
  fin_cases i <;> norm_num [oddMap] <;> ring

variable {E : Type*} [NormedAddCommGroup E] {M : E → E} {C δ : ℝ}

/-- The size `u` includes all coordinates. The vector `z i` holds the leading coordinates
at step `i + 2`. -/
structure Estimates (M : E → E) (C δ : ℝ) (u : ℕ → ℝ) (z : ℕ → E) : Prop where
  bound : 1 ≤ C
  scale : 0 ≤ δ
  nonneg : ∀ i, 0 ≤ u i
  growth : ∀ i, u (i+1) ≤ C * u i
  lipschitz : ∀ x y, ‖M x - M y‖ ≤ C * ‖x - y‖
  error : ∀ i, ‖z (i+1) - M (z i)‖ ≤ C * δ * u i
  recover : ∀ i, u (i+4) ≤ C * (δ * u i + ‖z i‖)

variable {u : ℕ → ℝ} {z : ℕ → E}

/-- A bound on growth for a fixed number of steps. -/
lemma Estimates.grow (h : Estimates M C δ u z) (i j : ℕ) :
    u (i+j) ≤ C ^ j * u i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (h.growth _).trans (mul_le_mul_of_nonneg_left ih (by linarith [h.bound]))

/-- The errors in the leading coordinates accumulate over a finite interval. -/
lemma Estimates.accumulate (h : Estimates M C δ u z) (i j : ℕ) :
    ‖z (i+j) - M^[j] (z i)‖ ≤ j * C ^ j * δ * u i := by
  have hc : 0 ≤ C := by linarith [h.bound]
  have hd := h.scale
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (M (z (i+j))) _).trans ?_
    have e := (h.error (i+j)).trans (mul_le_mul_of_nonneg_left (h.grow i j)
      (mul_nonneg hc hd))
    have f := (h.lipschitz _ _).trans (mul_le_mul_of_nonneg_left ih hc)
    refine (add_le_add e f).trans (le_of_eq ?_)
    push_cast
    ring

/-- If the leading map vanishes after `m` steps, the size contracts after `m + 4` steps. -/
theorem Estimates.block (h : Estimates M C δ u z) {m : ℕ} (hm : ∀ y, M^[m] y = 0) (i : ℕ) :
    u (i + (m+4)) ≤ (m+1 : ℝ) * C ^ (m+1) * δ * u i := by
  have hc : 0 ≤ C := by linarith [h.bound]
  have e := h.accumulate i m
  rw [hm, sub_zero] at e
  rw [← Nat.add_assoc]
  refine (h.recover _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h.grow i m) h.scale) e) hc).trans (le_of_eq ?_)
  ring

/-- A geometric bound on the size includes the incomplete block. -/
theorem Estimates.geometric (h : Estimates M C δ u z) {m : ℕ} (hm : ∀ y, M^[m] y = 0)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hb : (m+1 : ℝ) * C ^ (m+1) * δ ≤ q ^ (m+4)) (i : ℕ) :
    u i * q ^ (m+3) ≤ C ^ (m+3) * u 0 * q ^ i := by
  have hc := h.bound
  have h0 := h.nonneg 0
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < m+4
    · have e := h.grow 0 i
      rw [zero_add] at e
      have f := e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc
        (show i ≤ m+3 by omega)) h0)
      exact mul_le_mul f (pow_le_pow_of_le_one hq.le hq1 (by omega)) (by positivity)
        (by positivity)
    · let j := i - (m+4)
      have ej : i = j + (m+4) := by omega
      have a := ih j (by omega)
      have b := (h.block hm j).trans (mul_le_mul_of_nonneg_right hb (h.nonneg j))
      rw [ej, pow_add q j]
      calc
        _ ≤ (q ^ (m+4) * u j) * q ^ (m+3) := by gcongr
        _ = u j * q ^ (m+3) * q ^ (m+4) := by ring
        _ ≤ _ := by rw [← mul_assoc]; gcongr

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]

/-- The size estimate gives a bound on the statistical distance at each positive step. -/
theorem tv_of_estimates (P : Equiv.Perm V) {m : ℕ} (hm : ∀ y, M^[m] y = 0)
    {q r A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 0 < r)
    (hb : (m+1 : ℝ) * C ^ (m+1) * δ ≤ q ^ (m+4))
    (h : Estimates M C δ u z) (hu : u 0 ≤ A) (a : V)
    (he : ∀ i : ℕ, tv (diffLaw P (i+1) a) (unifNZ V) * r ^ (i+1) ≤ u i)
    (i : ℕ) : tv (diffLaw P (i+1) a) (unifNZ V) ≤
      C ^ (m+3) * A / q ^ (m+4) * (q / r) ^ (i+1) := by
  have hc := h.bound
  have e := (mul_le_mul_of_nonneg_right (he i) (pow_nonneg hq.le (m+3))).trans
    (h.geometric hm hq hq1 hb i)
  have f := e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), pow_succ q i,
    show m+4 = m+3+1 from rfl, pow_succ q (m+3)]
  field_simp
  exact f

/-- A recurrence for each initial difference bounds the spectral radius of the centered kernel.
The factor `r` scales each step of the recurrence. -/
theorem rate_of_estimates (P : Equiv.Perm V) {m : ℕ} (hm : ∀ y, M^[m] y = 0)
    {q r A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 0 < r) (hA : 0 < A) (hc : 1 ≤ C)
    (hb : (m+1 : ℝ) * C ^ (m+1) * δ ≤ q ^ (m+4))
    (start : ∀ a, a ≠ 0 → ∃ u z, Estimates M C δ u z ∧ u 0 ≤ A ∧
      ∀ i : ℕ, tv (diffLaw P (i+1) a) (unifNZ V) * r ^ (i+1) ≤ u i) :
    rate P ≤ q / r := by
  apply rate_le P (A := C ^ (m+3) * A / q ^ (m+4)) (by positivity) (by positivity)
  rintro (_ | i) hi a ha
  · omega
  obtain ⟨u,z,h,hu,he⟩ := start a ha
  exact tv_of_estimates P hm hq hq1 hr hb h hu a he i

/-- Once two geometric bounds separate, the faster bound stays below the slower one. -/
theorem compare {A B q b : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hqb : q < b)
    {k₀ : ℕ} (first : A * q ^ k₀ < B * b ^ k₀) {k : ℕ} (hk : k₀ ≤ k) :
    A * q ^ k < B * b ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact first
  | succ k _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hqb.le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right ih (hq.trans_lt hqb))

end KeyAlternating.Fast
