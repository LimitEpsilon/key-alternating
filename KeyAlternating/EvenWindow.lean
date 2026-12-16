import KeyAlternating.TraceBounds
import KeyAlternating.Threshold

/-!
# An even-width comparison with all one-step minimizers

The trace loss bound applies up to a quarter of the word count. On this
interval its square-root factor is at least 2⁻ᵏ. This is enough for the
same comparison threshold as for power maps.
-/

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {r : ℝ} {k : ℕ}

lemma window_fraction (hr : 2 ≤ r) (hk : 4*(k:ℝ) ≤ r) :
    ((1/2:ℝ)^k)^2 ≤ 1-k*(1-1/(1+2/r)^2) := by
  have hp : 0 < r := by linarith
  have step : 1-1/(1+2/r)^2 ≤ 4/(r+2) := by
    field_simp
    nlinarith
  have base : 2*(k:ℝ)+1 ≤ 4^k := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 3 by norm_num) k
    norm_num at h
    linarith
  have rem : 1/(2*(k:ℝ)+1) ≤ 1-k*(4/(r+2)) := by
    have h := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) k)
    field_simp
    linarith
  rw [← pow_mul,mul_comm k 2,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num,div_pow,one_pow]
  exact (one_div_le_one_div_of_le (by positivity) base).trans
    (rem.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left step (by positivity)) _))

/-- A statistical distance lower bound for each permutation whose one-step norm
is at most that of inversion. The starting difference may depend on the step. -/
theorem window_lower (Q : Equiv.Perm V) (hN : (Fintype.card V : ℝ) = r^2)
    (hr : 2 ≤ r) (hc : Contracts Q (((r+2)/r^2)^2)) (hk : 4*(k:ℝ) ≤ r) :
    1/2 * ((1/2)/r)^k ≤ worst Q k := by
  have hp : 0 < r := by linarith
  have n : (3:ℝ) ≤ Fintype.card V := by rw [hN]; nlinarith
  have bound : Contracts Q (((1+2/r)/r)^2) := by
    rw [show (1+2/r)/r = (r+2)/r^2 by field_simp]
    exact hc
  have frac := window_fraction hr hk
  have pos : 0 < ((1/2:ℝ)^k)^2 := by positivity
  have lt : k*(1-1/(1+2/r)^2) < 1 := by linarith
  have z := (trace_bounds Q (by exact_mod_cast n) hp hN.symm (by simp; positivity) bound k lt).2
  have coeff : 1/2 ≤ Real.sqrt (((Fintype.card V:ℝ)-2)/(2*(Fintype.card V-1))) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith) (by linarith)),
      le_div_iff₀ (by linarith)]
    linarith
  have a : 1/r ≤ (1+2/r)/r := div_le_div_of_nonneg_right (by simp; positivity) hp.le
  have b := (Real.le_sqrt (by positivity) (pos.le.trans frac)).mpr frac
  refine le_trans ?_ z
  rw [show (1/2:ℝ)/r = (1/r)*(1/2) by ring, mul_pow]
  exact mul_le_mul coeff (mul_le_mul (pow_le_pow_left₀ (by positivity) a k) b
    (by positivity) (by positivity)) (by positivity) (by positivity)

namespace Fast

/-- From step 25 through r/4 the fast permutation has smaller worst-case
statistical distance than each of these competitors. -/
theorem even_window {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
    (P : Equiv.Perm W) (Q : Equiv.Perm V) {C D s : ℝ}
    (hN : (Fintype.card V : ℝ) = r^2) (hr : 2 ≤ r) (hs : 0 < s)
    (track : Tracks P evenMap C D r s 1) (hc : 1 ≤ C) (hd : 0 < D)
    (h : threshold 2 1 C D < s) (hQ : Contracts Q (((r+2)/r^2)^2))
    (hk : 25 ≤ k) (endpt : 4*(k:ℝ) ≤ r) :
    worst P k < worst Q k := by
  obtain ⟨hq,hq',scale,small⟩ := step_small hc hd hs h
  exact (below P even_cancel track hc hd (by linarith) hs hq hq' scale small hk).trans_le
    (window_lower Q hN hr hQ endpt)

end Fast
end KeyAlternating
