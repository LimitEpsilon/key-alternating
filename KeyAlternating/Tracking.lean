import KeyAlternating.Trajectory

/-!
# Bounds for the state of the chain

We measure the arrays in the root mean square norm in each channel.
The maximum of the channel norms gives a uniform bound for the statistical distance.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y]

/-- Changing the normalization of a homogeneous recurrence preserves the estimates. -/
theorem Estimates.rescale {M : Z → Z} {D δ : ℝ} {u : ℕ → ℝ} {z : ℕ → Z}
    (h : Estimates M D δ u z) {t : ℝ} (ht : 0 ≤ t) (hm : ∀ v, M (t • v) = t • M v) :
    Estimates M D δ (fun i => t*u i) (fun i => t • z i) := by
  have norm (v : Z) : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  refine ⟨h.bound, h.scale, fun i => mul_nonneg ht (h.nonneg i), fun i => ?_,
    h.lipschitz, fun i => ?_, fun i => ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.growth _) ht
  · rw [hm, ← smul_sub, norm, mul_left_comm (D*δ)]
    exact mul_le_mul_of_nonneg_left (h.error _) ht
  · rw [norm, mul_left_comm δ, ← mul_add, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (h.recover _) ht

variable {K I : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]
    [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
local notation "r" => (Fintype.card K : ℝ)

abbrev ArraySpace (K I : Type*) [Fintype K] := I → EuclideanSpace ℝ K

/-- Divide by the square root of the word count before taking the Euclidean norm. -/
noncomputable def arrayCoord (s : ℝ) (p : K → I → ℝ) : ArraySpace K I :=
  fun b => WithLp.toLp 2 (fun i => p i b / s)

variable {s : ℝ}

lemma array_square (hs : s^2 = r) (p : K → I → ℝ) (b : I) :
    ‖arrayCoord s p b‖^2 = (∑ i, p i b ^ 2) / r := by
  simp only [EuclideanSpace.norm_sq_eq, arrayCoord, Real.norm_eq_abs, sq_abs,
    div_pow, hs, ← sum_div]

lemma array_le (hs : s^2 = r) (p : K → I → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i b, |p i b| ≤ u) : ‖arrayCoord s p‖ ≤ u := by
  refine (pi_norm_le_iff_of_nonneg hu).mpr fun b => le_of_sq_le_sq ?_ hu
  rw [array_square hs, div_le_iff₀ (by positivity : 0 < r)]
  refine (sum_le_sum (s := univ) (fun i _ => sq_le_sq.mpr ((h i b).trans (le_abs_self u)))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

lemma square_le (hs : s^2 = r) (p : K → I → ℝ) {u : ℝ}
    (h : ‖arrayCoord s p‖ ≤ u) (b : I) : ∑ i, p i b ^ 2 ≤ r*u^2 := by
  have a := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ b).trans h) 2
  rw [array_square hs, div_le_iff₀ (by positivity : 0 < r), mul_comm (u^2)] at a
  exact a

/-- The two arrays that contain the data. -/
noncomputable def State.data (v : State K I) (s : ℝ) :=
  (arrayCoord s v.p, arrayCoord s v.q)

namespace Channels

variable (C : Channels K I) (F : Update Z Y (ArraySpace K I × ArraySpace K I) (ArraySpace K I))
    (lead : State K I → Z) (a : K × K × I)

noncomputable def measure (s : ℝ) (k : ℕ) :=
  F.size (fun j => lead (C.state s a j)) (fun j => (C.state s a j).data s)
    (fun j => arrayCoord s (C.state s a j).h) k

/-- The size of the state controls the distance for each starting difference. -/
theorem measured_exit (hs : 0 < s) (hsq : s^2 = r) (hl : Fintype.card I ≤ 2)
    (k : ℕ) (hE : ∀ b, |(C.state s a k).E b| ≤ ‖lead (C.state s a k)‖) :
    tv (diffLaw C.P (k+1) a) (unifNZ (K × K × I)) * r^(k+1) ≤
      4*r * C.measure F lead a s k := by
  let u := C.measure F lead a s k
  let v := C.state s a k
  have bnd : ‖(lead v, F.Y (v.data s))‖ ≤ u ∧ ‖v.data s‖ ≤ u ∧ ‖arrayCoord s v.h‖ ≤ u :=
    F.size_bounds (fun j => lead (C.state s a j)) (fun j => (C.state s a j).data s)
      (fun j => arrayCoord s (C.state s a j).h) k
  obtain ⟨hw,hx,hh⟩ := bnd
  have hu := (norm_nonneg _).trans hh
  rw [Prod.norm_def, max_le_iff] at hw
  rw [State.data, Prod.norm_def, max_le_iff] at hx
  have grow : u ≤ 2*u := by linarith
  rw [show 4*r*C.measure F lead a s k = 2*r*(2*u) by unfold u; ring]
  apply C.exit_bound s a hs hsq (by exact_mod_cast hl) k (by positivity)
  · exact fun b => (hE b).trans (hw.1.trans grow)
  · intro b
    rw [sum_add_distrib]
    refine (add_le_add (square_le hsq v.p hx.1 b) (square_le hsq v.q hx.2 b)).trans ?_
    nlinarith [show 0 ≤ r * u^2 by positivity]
  · exact square_le hsq v.h (hh.trans grow)

/-- The size at entry follows from the array bounds and the norm of the tests. -/
theorem measured_initial (ha : a ≠ 0) (hs : 1 ≤ s) (hsq : s^2 = r)
    {D : ℝ} (h : F.Bounds D (1/s))
    (hz : ‖lead (C.state s a 0)‖ ≤ 4*s^Fintype.card I) :
    C.measure F lead a s 0 ≤ 4*D*s^Fintype.card I := by
  have hs' : 0 < s := by linarith
  have hd := h.large
  have es : s ≤ s^Fintype.card I := by
    simpa using pow_le_pow_right₀ hs (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have he : 4*s^Fintype.card I ≤ 4*D*s^Fintype.card I := by
    gcongr
    linarith
  let v := C.state s a 0
  have hx : ‖v.data s‖ ≤ 4*s^Fintype.card I := by
    rw [State.data, Prod.norm_def, max_le_iff]
    have u : 4*s ≤ 4*s^Fintype.card I := by gcongr
    exact ⟨(array_le hsq v.p (by positivity) (fun i b => (C.initial s a ha hs' i b).2.1)).trans u,
      (array_le hsq v.q (by positivity) (fun i b => (C.initial s a ha hs' i b).2.2.1)).trans u⟩
  have hh := array_le hsq v.h (show 0 ≤ 2*s by positivity)
    (fun i b => (C.initial s a ha hs' i b).2.2.2)
  unfold measure Update.size
  rw [Prod.norm_def]
  refine max_le (max_le (hz.trans he) ?_) (max_le (hx.trans he) (hh.trans (le_trans ?_ he)))
  · exact (h.test _).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (le_of_eq (by ring)))
  · linarith

/-- An update on the arrays of the actual chain gives the bounds used in the comparison. -/
theorem tracks (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I ≤ 2)
    {D : ℝ} (h : F.Bounds D (1/s))
    (hm : ∀ t : ℝ, ∀ v, F.main (t • v) = t • F.main v)
    (hz : ∀ a, a ≠ 0 → ‖lead (C.state s a 0)‖ ≤ 4*s^Fintype.card I)
    (hE : ∀ a, a ≠ 0 → ∀ k b, |(C.state s a k).E b| ≤ ‖lead (C.state s a k)‖)
    (ho : ∀ a, a ≠ 0 → F.Orbit (fun j => lead (C.state s a j))
      (fun j => (C.state s a j).data s) (fun j => arrayCoord s (C.state s a j).h)) :
    Tracks C.P F.main (Update.constant D) (16*D) r s (Fintype.card I) := by
  intro x hx
  have hs' : 0 < s := by linarith
  have b := (Update.estimates h (ho x hx)).rescale (by positivity : 0 ≤ 4*r) (hm _)
  refine ⟨_,_,b,?_,fun i => C.measured_exit F lead x hs' hsq hl i (hE x hx i)⟩
  refine (mul_le_mul_of_nonneg_left (C.measured_initial F lead x hx hs hsq h (hz x hx))
    (by positivity : 0 ≤ 4*r)).trans (le_of_eq ?_)
  rw [pow_add, hsq]
  ring

end Channels
end KeyAlternating.Fast
