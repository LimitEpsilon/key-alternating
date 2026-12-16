import KeyAlternating.SymmetricRate

/-!
# A permanent comparison after quadratically many steps

The larger one-step norm of the involution supplies a lower bound for its
worst-start distance at every step. For the other permutation a powered norm
bound suffices. Bernoulli's inequality gives a factor of two every n+1 steps.
-/

open Filter Topology

namespace KeyAlternating

variable {n k : ℕ}
local notation "r" => (((n:ℝ)+1)/(n+2))

/-- Three blocks of n doublings absorb a prefactor N² and leave a gain of N. -/
lemma geometric_factor_cutoff (hn : 3 ≤ n) (hk : 4*n^2 ≤ k) :
    ((2:ℝ)^n)^3 * r^k ≤ 1 := by
  have step : (2:ℝ) ≤ (1+1/((n:ℝ)+1))^(n+1) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((n:ℝ)+1) by
      exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) (n+1)
    rw [Nat.cast_add,Nat.cast_one,mul_one_div_cancel (by positivity : (n:ℝ)+1 ≠ 0)] at h
    norm_num at h ⊢
    exact h
  have size : (n+1)*(n*3) ≤ k := by
    refine le_trans ?_ hk
    nlinarith [Nat.mul_le_mul_left n hn]
  have eq : r = (1+1/((n:ℝ)+1))⁻¹ := by
    field_simp
    ring
  rw [eq,inv_pow,← div_eq_mul_inv,div_le_one (by positivity),← pow_mul]
  refine (pow_le_pow_left₀ (by norm_num) step (n*3)).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by simp; positivity) size

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2^n) (hn : 3 ≤ n) (A Q : Equiv.Perm V)
local notation "N" => (Fintype.card V : ℝ)
local notation "H" => (Real.sqrt N)

variable (hI : A.symm = A)
    (hA : 1+2/(n:ℝ) ≤ Real.sqrt (Fintype.card V) * poweredNorm A 1)
    (hQ : ∀ k : ℕ, 0 < k → poweredNorm Q k ≤
      (Fintype.card V : ℝ) * ((1+1/(n:ℝ))/Real.sqrt (Fintype.card V))^k)

include hV hn hI hA hQ

/-- The bound is geometric in k, with ratio (n+1)/(n+2) strictly below one. -/
theorem reversal_geometric (hk : 0 < k) :
    worst Q k ≤ N^2 * r^k * worst A k := by
  have hN : 3 ≤ Fintype.card V := by
    rw [hV]
    exact le_trans (by decide : 3 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hn)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hH : 0 < H := by positivity
  have bound : (1+2/(n:ℝ))/H ≤ poweredNorm A 1 := by
    rw [div_le_iff₀ hH,mul_comm]
    exact hA
  have lower := (pow_le_pow_left₀ (by positivity) bound k).trans
    (involution_tv_lower A hI hN hk)
  have sz : Real.sqrt (N-2) ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [sq_nonneg (N-1)]⟩
  have eq : (1+1/(n:ℝ))/H = r * ((1+2/(n:ℝ))/H) := by
    field_simp
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    2 * worst Q k ≤ Real.sqrt (N-2) * poweredNorm Q k :=
      worst_le_poweredNorm Q (by omega) k
    _ ≤ N * (N * ((1+1/(n:ℝ))/H)^k) :=
      mul_le_mul sz (hQ k hk) (poweredNorm_spec Q k).1 (by positivity)
    _ = N^2 * r^k * ((1+2/(n:ℝ))/H)^k := by rw [eq,mul_pow]; ring
    _ ≤ N^2 * r^k * (2 * worst A k) := mul_le_mul_of_nonneg_left lower (by positivity)
    _ = 2 * (N^2 * r^k * worst A k) := by ring

/-- At every step from 4n² onward, Q's distance is at most 1/N of A's. -/
theorem reversal_cutoff (hk : 4*n^2 ≤ k) : N * worst Q k ≤ worst A k := by
  have h : N^3 * r^k ≤ 1 := by
    rw [hV,Nat.cast_pow,Nat.cast_ofNat]
    exact geometric_factor_cutoff hn hk
  have pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  calc
    N * worst Q k ≤ N * (N^2 * r^k * worst A k) :=
      mul_le_mul_of_nonneg_left (reversal_geometric hV hn A Q hI hA hQ pos) (by positivity)
    _ = N^3 * r^k * worst A k := by ring
    _ ≤ worst A k := mul_le_of_le_one_left (NNReal.coe_nonneg _) h

omit hQ in
private lemma reversal_worst_pos (hk : 0 < k) : 0 < worst A k := by
  have hN : 3 ≤ Fintype.card V := by
    rw [hV]
    exact le_trans (by decide : 3 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hn)
  have hp : 0 < poweredNorm A 1 :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hA) (by positivity)
  have hw : 0 < 2 * worst A k := (pow_pos hp k).trans_le (involution_tv_lower A hI hN hk)
  linarith

/-- A's positive lower bound makes the comparison strict after the cutoff. -/
theorem reversal_strict (hk : 4*n^2 ≤ k) : worst Q k < worst A k := by
  have hN : 1 < N := by
    rw [hV,Nat.cast_pow,Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ N by positivity)
  exact (reversal_cutoff hV hn A Q hI hA hQ hk).trans_lt
    (lt_mul_of_one_lt_left (reversal_worst_pos hV hn A hI hA hk') hN)

/-- At a fixed width the ratio of the two worst errors decays geometrically. -/
theorem reversal_ratio_le (hk : 0 < k) : worst Q k / worst A k ≤ N^2 * r^k :=
  (div_le_iff₀ (reversal_worst_pos hV hn A hI hA hk)).mpr
    (reversal_geometric hV hn A Q hI hA hQ hk)

/-- The ratio of worst-start distances tends to zero at each fixed width. -/
theorem reversal_ratio_tendsto :
    Tendsto (fun k => worst Q k / worst A k) atTop (𝓝 0) := by
  have lt : r < 1 := by rw [div_lt_one (by positivity)]; linarith
  have t : Tendsto (fun k : ℕ => N^2 * r^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).const_mul (N^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact reversal_ratio_le hV hn A Q hI hA hQ hk

end KeyAlternating
