import KeyAlternating.Coordinates

/-!
# The arrays for one Walsh step

The representation uses 3 arrays on a word and the optional bit.
The first step gives bounds on each entry. The squared norm of the arrays
bounds the statistical distance at the end.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K I : Type*} [Fintype K] [Fintype I] [Zero K] [DecidableEq K]

local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- The constant term for each bit and the 3 arrays of the recurrence. -/
structure State (K I : Type*) where
  E : I → ℝ
  p : K → I → ℝ
  q : K → I → ℝ
  h : K → I → ℝ

/-- The array of Walsh coordinates. The value at data mask 0 uses the exceptional column. -/
noncomputable def State.read (v : State K I) (ξ : K → ℝ) (s : ℝ) (a z : K) (b : I) : ℝ :=
  if z = 0 then v.h a b / s
  else (v.E b + (v.p z b + ξ a * v.q z b) / s) / r

/-- The row sum at input mask `i`. -/
noncomputable def row (f : K → K → I → ℝ) (i : K) (b : I) := ∑ j, f i j b

/-- The signed row sum reads the cross term from the repeated multiplier. -/
noncomputable def signedRow (f : K → K → I → ℝ) (χ : K → ℝ) (i : K) (b : I) :=
  ∑ j, χ j * f i j b

variable (B : K → K) (χ : K → ℝ) (phase : K → I → ℝ) (U : I → K → K → ℝ)

/-- The state after one step. The input `f` uses the mask order before the output map. -/
noncomputable def enter (s : ℝ) (f : K → K → I → ℝ) : State K I where
  E b := ∑ i, row f i b
  p z b := if z = 0 then 0 else s * (row f (B z) b - row f 0 b)
  q z b := if z = 0 then 0 else 2 * s * phase z b * signedRow f χ (B z) b
  h a b := s * r * ∑ j, U b a j * f 0 j b

/-- One step in the order of the input masks. -/
noncomputable def maskStep (ξ : K → ℝ) (f : K → K → I → ℝ) (a z : K) (b : I) :=
  if z = 0 then r * ∑ j, U b a j * f 0 j b
  else ((∑ i ∈ univ.erase 0, row f i b) + row f (B z) b +
    2 * phase z b * ξ a * signedRow f χ (B z) b) / r

/-- The state represents the result of the first step exactly. -/
theorem read_enter {s : ℝ} (hs : 0 < s) (ξ : K → ℝ) (f : K → K → I → ℝ) :
    (enter B χ phase U s f).read ξ s = maskStep B χ phase U ξ f := by
  funext a z b
  simp only [State.read, enter, maskStep]
  split_ifs with hz
  · field_simp
  · rw [sum_erase_eq_sub (mem_univ _)]
    field_simp
    ring

/-- Each ordinary and signed row sum has magnitude at most 2 at entry. -/
lemma row_bound (f : K → K → I → ℝ) (hf : ∀ i j b, |f i j b| ≤ 2/r)
    (hχ : ∀ j, |χ j| ≤ 1) (i : K) (b : I) :
    |row f i b| ≤ 2 ∧ |signedRow f χ i b| ≤ 2 := by
  have hr : 0 < r := by positivity
  have total : ∑ _ : K, (2:ℝ)/r = 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hf i j b)).trans total.le)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans total.le)
    intro j _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ _)).trans (hf i j b)

/-- Bounds on every entry of the state after the first step. -/
theorem enter_bounds {s : ℝ} (hs : 0 < s) (f : K → K → I → ℝ)
    (hf : ∀ i j b, |f i j b| ≤ 2/r) (hχ : ∀ j, |χ j| ≤ 1)
    (hphase : ∀ z b, |phase z b| ≤ 1)
    (hn : ∀ b a j, 0 ≤ U b a j) (hu : ∀ b a, ∑ j, U b a j ≤ 1) (z : K) (b : I) :
    let v := enter B χ phase U s f
    |v.E b| ≤ 2*r ∧ |v.p z b| ≤ 4*s ∧ |v.q z b| ≤ 4*s ∧ |v.h z b| ≤ 2*s := by
  have hr : 0 < r := by positivity
  have row_le (i : K) := (row_bound χ f hf hχ i b).1
  have signed := (row_bound χ f hf hχ (B z) b).2
  simp only [enter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => row_le i).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  · split_ifs
    · simp; positivity
    rw [abs_mul, abs_of_pos hs]
    have bound := (abs_sub _ _).trans (add_le_add (row_le (B z)) (row_le 0))
    nlinarith
  · split_ifs
    · simp; positivity
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*s)]
    refine (mul_le_mul (mul_le_of_le_one_right (by positivity) (hphase z b)) signed
      (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [abs_mul, abs_of_pos (by positivity : 0 < s*r)]
    have entry (j : K) : |U b z j * f 0 j b| ≤ U b z j * (2/r) := by
      rw [abs_mul, abs_of_nonneg (hn _ _ _)]
      exact mul_le_mul_of_nonneg_left (hf 0 j b) (hn _ _ _)
    have h := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun j _ => entry j)
    rw [← sum_mul] at h
    have e := h.trans (mul_le_of_le_one_left (by positivity) (hu b z))
    refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ s*r)).trans (le_of_eq ?_)
    field_simp

/-- The constant term vanishes in even dimension when the input has sum 0. -/
theorem enter_even [Unique I] (s : ℝ) (f : K → K → I → ℝ)
    (hf : ∑ i, ∑ j, ∑ b, f i j b = 0) (b : I) :
    (enter B χ phase U s f).E b = 0 := by
  have e (i j : K) : ∑ w, f i j w = f i j b := by simp [Subsingleton.elim b default]
  simp only [e] at hf
  exact hf

/-- The energy in a bit channel is bounded by the squared norms of the 3 arrays
and the square of its constant term. -/
theorem State.channel_energy (v : State K I) (ξ : K → ℝ) (hξ : ∀ a, ξ a ^ 2 = 1)
    {s : ℝ} (hs : s ^ 2 = r) (b : I) :
    ∑ a, ∑ z, v.read ξ s a z b ^ 2 ≤
      3 * v.E b ^ 2 + 3 * (∑ z, (v.p z b ^ 2 + v.q z b ^ 2)) / r^2 +
      (∑ a, v.h a b ^ 2) / r := by
  have hr : 0 < r := by positivity
  have point (a z : K) : v.read ξ s a z b ^ 2 ≤
      3 / r^2 * (v.E b ^ 2 + (v.p z b ^ 2 + v.q z b ^ 2) / r) +
      if z = 0 then v.h a b ^ 2 / r else 0 := by
    by_cases hz : z = 0
    · rw [State.read, ite_eq_left hz, div_pow, hs, ite_eq_left hz]
      exact le_add_of_nonneg_left (by positivity)
    rw [State.read, ite_eq_right hz, div_pow, ite_eq_right hz, add_zero, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    let x := v.p z b / s
    let y := ξ a * v.q z b / s
    have e : (v.p z b ^ 2 + v.q z b ^ 2) / r = x^2 + y^2 := by
      unfold x y
      rw [div_pow, div_pow, hs, mul_pow, hξ, one_mul, add_div]
    rw [e, add_div]
    change (v.E b + (x + y)) ^ 2 ≤ _
    nlinarith [sq_nonneg (v.E b - x), sq_nonneg (v.E b - y), sq_nonneg (x-y)]
  refine (sum_le_sum fun a _ => sum_le_sum fun z _ => point a z).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← sum_div,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Root mean square bounds on the 3 arrays give a uniform bound on the full energy. -/
theorem State.energy_le (v : State K I) (ξ : K → ℝ) (hξ : ∀ a, ξ a ^ 2 = 1)
    {s : ℝ} (hs : s ^ 2 = r) (hl : l ≤ 2) {u : ℝ}
    (he : ∀ b, |v.E b| ≤ u)
    (hx : ∀ b, ∑ z, (v.p z b ^ 2 + v.q z b ^ 2) ≤ r * u^2)
    (hh : ∀ b, ∑ a, v.h a b ^ 2 ≤ r * u^2) :
    ∑ b, ∑ a, ∑ z, v.read ξ s a z b ^ 2 ≤ 14*u^2 := by
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  have per (b : I) : ∑ a, ∑ z, v.read ξ s a z b ^ 2 ≤ 7*u^2 := by
    refine (v.channel_energy ξ hξ hs b).trans ?_
    have e : v.E b ^ 2 ≤ u^2 := (sq_le_sq.mpr ((he b).trans (le_abs_self u)))
    have x : 3 * (∑ z, (v.p z b ^ 2 + v.q z b ^ 2)) / r^2 ≤ 3*u^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hx b, mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith) (sq_nonneg u)]
    have h : (∑ a, v.h a b ^ 2) / r ≤ u^2 := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hh b
    linarith
  refine (sum_le_sum (fun b _ => per b)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg u)]

end KeyAlternating.Fast
