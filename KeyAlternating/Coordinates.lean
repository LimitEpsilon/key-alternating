import KeyAlternating.WalshStep
import KeyAlternating.Returns
import KeyAlternating.TrackingBound

/-!
# The statistical distance in Walsh coordinates

The Walsh squares propagate the error from each input difference.
A representation of one step in these coordinates gives bounds for the comparison.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
local notation "N" => (Fintype.card V : ℝ)
local notation "Dual" => Module.Dual (ZMod 2) V
variable (d : V ≃ Module.Dual (ZMod 2) V)

/-- The unnormalized Walsh transform in the order of the masks given by `d`. -/
noncomputable def transform (p : V → ℝ) (i : V) : ℝ :=
  ∑ a, p a * chi (d i a)

/-- The Walsh characters for distinct differences are orthogonal. -/
lemma orthogonal (a b : V) :
    ∑ i, (chi (d i a) : ℝ) * chi (d i b) = if a = b then N else 0 := by
  let : Fintype Dual := Fintype.ofFinite _
  have card : Fintype.card Dual = Fintype.card V := (Fintype.card_congr d).symm
  have h := sum_dual_chi (a+b)
  rw [← d.sum_comp (fun u : Dual => chi (u (a+b))), card] at h
  have eq : a+b = 0 ↔ a = b := by rw [← two_sub_eq_add, sub_eq_zero]
  simp only [map_add, chi_add, eq] at h
  exact_mod_cast h

/-- Walsh inversion for real errors. -/
lemma invert (p : V → ℝ) (a : V) :
    ∑ i, transform d p i * chi (d i a) = N * p a := by
  simp only [transform, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, orthogonal, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The sum of the Walsh squares is the group size times the squared two-norm. -/
lemma energy (p : V → ℝ) : ∑ i, transform d p i ^ 2 = N * ∑ b, p b ^ 2 := by
  have e (i : V) : transform d p i ^ 2 =
      ∑ b, p b * (transform d p i * chi (d i b)) := by
    rw [sq, transform, sum_mul]
    exact sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [sum_comm]
  simp only [← mul_sum, invert, sq, mul_left_comm (p _) N]

/-- The Walsh squares act on columns. The factor `r` scales each step. -/
noncomputable def advance (P : Equiv.Perm V) (r : ℝ) (f : V → ℝ) (j : V) : ℝ :=
  r * ∑ i, f i * ((walsh P (d i) (d j) : ℝ) / N)^2

/-- Walsh coordinates convert one step of the difference chain to a sum of Walsh squares. -/
lemma transform_step (P : Equiv.Perm V) (p : V → ℝ) (j : V) :
    ∑ i, transform d p i * ((walsh P (d i) (d j) : ℝ) / N)^2 =
      transform d (fun b => ∑ a, p a * kernel P a b) j := by
  have hp := KeyAlternating.card_pos (G := V)
  simp_rw [walsh_kernel, ← mul_div_assoc, ← sum_div]
  rw [div_eq_iff hp.ne']
  simp only [mul_sum]
  rw [sum_comm]
  unfold transform
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have e := invert d p a
  calc
    _ = (∑ i, transform d p i * chi (d i a)) * kernel P a b * chi (d j b) := by
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun i _ => by unfold transform; simp only [← sum_mul]; ring
    _ = _ := by rw [e]; ring

/-- The scaled error from the input difference `a` after `k` steps. -/
noncomputable def error (P : Equiv.Perm V) (r : ℝ) (a : V) (k : ℕ) (i : V) : ℝ :=
  r^k * transform d (fun b => diffLaw P k a b - unifNZ V b) i

theorem error_step (P : Equiv.Perm V) (r : ℝ) (a : V) (k : ℕ) :
    error d P r a (k+1) = advance d P r (error d P r a k) := by
  funext j
  simp only [error, advance, mul_assoc, ← mul_sum]
  rw [transform_step]
  simp only [sub_mul, sum_sub_distrib, unifNZ_stationary, diffLaw, pow_succ', mul_assoc]

/-- The Euclidean norm of the error in Walsh coordinates bounds the statistical distance. -/
theorem error_tv (P : Equiv.Perm V) {r : ℝ} (hr : 0 < r) (a : V) (k : ℕ)
    {u : ℝ} (hu : 0 ≤ u) (he : ∑ i, error d P r a k i ^ 2 ≤ (2*u)^2) :
    tv (diffLaw P k a) (unifNZ V) * r^k ≤ u := by
  let p := fun b => diffLaw P k a b - unifNZ V b
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) (fun b => |p b|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  simp only [error, mul_pow, ← mul_sum, energy] at he
  have e : (r^k * ∑ b, |p b|)^2 ≤ (2*u)^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by rw [mul_pow 2]; exact he)
  have := le_of_sq_le_sq e (by positivity)
  change 1 / 2 * (∑ b, |p b|) * r ^ k ≤ u
  linarith

/-- A point mass minus the uniform difference distribution gives bounded Walsh coordinates. -/
lemma initial_error (P : Equiv.Perm V) (r : ℝ) {a : V} (ha : a ≠ 0) (i : V) :
    |error d P r a 0 i| ≤ 2 := by
  have hN : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V), a, Ne.symm ha⟩
  rw [error, pow_zero, one_mul, transform]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e (b : V) : |(chi (d i b) : ℝ)| = 1 := by simp [chi]; split_ifs <;> norm_num
  have bound (b : V) : |(diffLaw P 0 a b - unifNZ V b) * (chi (d i b) : ℝ)| ≤
      diffLaw P 0 a b + unifNZ V b := by
    rw [abs_mul, e, mul_one]
    have hu : 0 ≤ unifNZ V b := by
      have : 0 < N - 1 := by linarith
      unfold unifNZ
      split_ifs <;> positivity
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (diffLaw_nonneg P 0 a b), abs_of_nonneg hu])
  refine (sum_le_sum (fun b _ => bound b)).trans ?_
  rw [sum_add_distrib, sum_diffLaw, sum_uniform hN]
  norm_num

variable {Z Y X H : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Y]
    [NormedAddCommGroup X] [NormedAddCommGroup H]

/-- The update of the coordinates determines the next state. -/
def Update.step (F : Update Z Y X H) (p : Z × X × H) : Z × X × H :=
  let w := (p.1, F.Y p.2.1)
  (F.next w, F.Φ w + F.L p.2.2, F.Γ w + F.G p.2.1)

/-- The size includes the leading coordinates and the tests. -/
noncomputable def Update.stateSize (F : Update Z Y X H) (p : Z × X × H) : ℝ :=
  max ‖(p.1, F.Y p.2.1)‖ (max ‖p.2.1‖ ‖p.2.2‖)

/-- A representation of one Walsh step suffices for all times.
The predicate `valid` specifies the relations among the coordinates. -/
theorem tracks_of_step (P : Equiv.Perm V) (F : Update Z Y X H)
    {r s C D : ℝ} {l : ℕ} (hr : 0 < r) (b : F.Bounds C (1/s))
    (decode : Z × X × H → V → ℝ) (valid : Z × X × H → Prop)
    (start : ∀ a, a ≠ 0 → ∃ p, valid p ∧ F.stateSize p ≤ D * s^(l+2) ∧
      decode p = advance d P r (error d P r a 0))
    (step : ∀ p, valid p → valid (F.step p) ∧
      decode (F.step p) = advance d P r (decode p))
    (energy_bound : ∀ p, valid p → ∑ i, decode p i ^ 2 ≤ (2 * F.stateSize p)^2) :
    Tracks P F.main (Update.constant C) D r s l := by
  intro a ha
  obtain ⟨p,hp,hsize,he⟩ := start a ha
  let v (i : ℕ) := F.step^[i] p
  have next (i : ℕ) : v (i+1) = F.step (v i) := Function.iterate_succ_apply' _ _ _
  have orbit : F.Orbit (fun i => (v i).1) (fun i => (v i).2.1) (fun i => (v i).2.2) := by
    constructor <;> intro i <;> rw [next] <;> rfl
  have state (i : ℕ) : valid (v i) ∧ decode (v i) = error d P r a (i+1) := by
    induction i with
    | zero => exact ⟨hp, he.trans (error_step d P r a 0).symm⟩
    | succ i ih =>
      rw [next, error_step d P r a (i+1), ← ih.2]
      exact step _ ih.1
  have est := Update.estimates b orbit
  refine ⟨_, _, est, hsize, fun i => error_tv d P hr a (i+1) (est.nonneg i) ?_⟩
  rw [← (state i).2]
  exact energy_bound _ (state i).1

end KeyAlternating.Fast
