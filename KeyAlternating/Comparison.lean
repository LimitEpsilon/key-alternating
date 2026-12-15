import KeyAlternating.Decay
import KeyAlternating.PowerRate

/-!
# Comparison from a fixed number of steps

The size at entry and the contraction over a block give a threshold for the comparison.
The threshold counts steps of the difference chain.
-/

namespace KeyAlternating.Fast

variable {E : Type*} [NormedAddCommGroup E] {M : E → E} {m : ℕ}
  {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
  {r s C D q : ℝ}

/-- A bound on the size at entry for each start and on the error at each step. -/
def Tracks (P : Equiv.Perm V) (M : E → E) (C D r s : ℝ) (l : ℕ) : Prop :=
  ∀ a, a ≠ 0 → ∃ u z, Estimates M C (1/s) u z ∧ u 0 ≤ D * s ^ (l+2) ∧
    ∀ i : ℕ, tv (diffLaw P (i+1) a) (unifNZ V) * r ^ (i+1) ≤ u i

/-- Each complete block supplies a factor `1 / s`. One extra step gives strict inequality. -/
lemma below [Module (ZMod 2) V] (P : Equiv.Perm V) (hm : ∀ y, M^[m] y = 0)
    {l : ℕ} (track : Tracks P M C D r s l)
    (hc : 1 ≤ C) (hd : 0 < D) (hr : 0 < r) (hs : 0 < s)
    (hq : 0 < q) (hq' : q < 1/2)
    (scale : q ^ (m+4) = (m+1 : ℝ) * C ^ (m+1) / s)
    (small : C^(m+3) * D * ((m+1 : ℝ)*C^(m+1))^(l+2) * q *
      2^((m+4)*(l+3)+1) < 1/2)
    {k : ℕ} (hk : (m+4)*(l+3)+1 ≤ k) :
    worst P k < 1/2 * ((1/2)/r)^k := by
  let A := C^(m+3) * (D*s^(l+2)) / q^(m+4)
  have hA : 0 ≤ A := by unfold A; positivity
  have first : A * (q/r)^((m+4)*(l+3)+1) < 1/2 * ((1/2)/r)^((m+4)*(l+3)+1) := by
    rw [div_pow, div_pow (1/2 : ℝ) r, ← mul_div_assoc, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (by positivity)]
    unfold A
    rw [pow_succ q ((m+4)*(l+3)), pow_mul q, pow_succ (q^(m+4)) (l+2), scale, div_pow (1:ℝ), one_pow, div_pow _ s]
    field_simp at small ⊢
    exact small
  apply lt_of_le_of_lt _ (compare hA (by positivity) (div_lt_div_of_pos_right hq' hr) first hk)
  apply worst_le P k (by positivity)
  intro a ha
  obtain ⟨u,z,h,hu,he⟩ := track a ha
  cases k with
  | zero => omega
  | succ i =>
    exact tv_of_estimates P hm hq (by linarith) hr
      (by rw [scale, mul_one_div]) h hu a he i

/-- In odd dimension the comparison with every start under condition (★) begins at step 46. -/
theorem odd_compare [Module (ZMod 2) V] (P Q : Equiv.Perm V)
    (hN : (Fintype.card V : ℝ) = 2*r^2) (hr : 2 ≤ r) (hs : 0 < s)
    (track : Tracks P oddMap C D r s 2) (hc : 1 ≤ C) (hd : 0 < D)
    (hq : 0 < q) (hq' : q < 1/2) (scale : q ^ 9 = 6*C^6/s)
    (small : C^8 * D * (6*C^6)^4 * q * 2^46 < 1/2)
    (hQ : Star Q) {a : V} (ha : a ≠ 0) {k : ℕ} (hk : 46 ≤ k) :
    worst P k < tv (diffLaw Q k a) (unifNZ V) := by
  refine (below P odd_cancel track hc hd (by linarith) hs hq hq'
    (by norm_num; exact scale) (by norm_num at small ⊢; exact small) hk).trans_le ?_
  have lower := star_tv_lower Q hQ k ha
  rw [hN] at lower
  have hp : 0 < 2*r^2-1 := by nlinarith
  have hr' : 0 < r := by linarith
  apply le_of_sq_le_sq _ (tv_nonneg _ _)
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have e : ((1/2 : ℝ)/r)^2 ≤ 1/(2*r^2) := by field_simp; norm_num
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e k)
    (sq_nonneg (1/2 : ℝ))).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*(2*r^2-1) by positivity)
  refine le_trans ?_ lower
  rw [div_pow (1:ℝ) (2*r^2), one_pow, ← mul_assoc, mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- In even dimension the comparison with every start of a minimizing power begins at step 25. -/
theorem even_compare [Module (ZMod 2) V] {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Module (ZMod 2) K] {j : ℕ} (hK : Fintype.card K = 2^(2*j)) (hj : 1 ≤ j)
    (P : Equiv.Perm V) (Q : Equiv.Perm K) (hs : 0 < s)
    (track : Tracks P evenMap C D (2^j) s 1) (hc : 1 ≤ C) (hd : 0 < D)
    (hq : 0 < q) (hq' : q < 1/2) (scale : q ^ 6 = 3*C^3/s)
    (small : C^5 * D * (3*C^3)^3 * q * 2^25 < 1/2)
    {e : ℕ} (he : ∀ x, Q x = x ^ e)
    (hQ : Contracts Q ((((2 : ℝ)^j + 2) / Fintype.card K) ^ 2))
    {a : K} (ha : a ≠ 0) {k : ℕ} (hk : 25 ≤ k) :
    worst P k < tv (diffLaw Q k a) (unifNZ K) := by
  refine (below P even_cancel track hc hd (by positivity) hs hq hq'
    (by norm_num; exact scale) (by norm_num at small ⊢; exact small) hk).trans_le ?_
  refine le_trans ?_ (Even.power_tv_lower hK hj Q he hQ ha k)
  have hr : 1 < (2:ℝ)^j := one_lt_pow₀ (by norm_num) (by omega)
  have hN : (Fintype.card K : ℝ) = ((2:ℝ)^j)^2 := by rw [hK, pow_mul']; push_cast; rfl
  rw [hN]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) _ k) (by positivity)
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith

end KeyAlternating.Fast
