import KeyAlternating.Comparison

/-!
# An explicit threshold on the word size

One lower bound on the square root of the word size works for the spectral radius
and for the comparison at all later steps.
-/

namespace KeyAlternating.Fast

variable {m l : ℕ} {C D s r : ℝ}

/-- The constant in the bound for a block. -/
def blockFactor (m : ℕ) (C : ℝ) := (m+1 : ℝ) * C^(m+1)

/-- The coefficient of the last factor in the comparison at its first step. -/
def firstFactor (m l : ℕ) (C D : ℝ) :=
  C^(m+3) * D * (blockFactor m C)^(l+2) * 2^((m+4)*(l+3)+1)

/-- Above this threshold the comparison holds from step 25 or 46. -/
def threshold (m l : ℕ) (C D : ℝ) :=
  blockFactor m C * (2 * (1 + firstFactor m l C D))^(m+4)

/-- The per-step factor after scaling the operator by the word size. -/
noncomputable def stepFactor (m : ℕ) (C s : ℝ) := (blockFactor m C / s)^((↑(m+4 : ℕ) : ℝ)⁻¹)

/-- The two smallness conditions follow from the single lower bound on `s`. -/
theorem step_small (hc : 1 ≤ C) (hd : 0 < D) (hs : 0 < s) (h : threshold m l C D < s) :
    let q := stepFactor m C s
    0 < q ∧ q < 1/2 ∧ q^(m+4) = (m+1 : ℝ)*C^(m+1)/s ∧
    C^(m+3) * D * ((m+1 : ℝ)*C^(m+1))^(l+2) * q * 2^((m+4)*(l+3)+1) < 1/2 := by
  let q := stepFactor m C s
  let A := firstFactor m l C D
  have ha : 0 < A := by unfold A firstFactor blockFactor; positivity
  have hq : 0 < q := by unfold q stepFactor blockFactor; positivity
  have eq : q^(m+4) = blockFactor m C / s :=
    Real.rpow_inv_natCast_pow (by unfold blockFactor; positivity) (by omega)
  have sm : (2 * (1 + A)) * q < 1 := by
    by_contra! he
    have g := one_le_pow₀ he (n := m+4)
    rw [mul_pow, eq, ← mul_div_assoc, le_div_iff₀ hs, one_mul, mul_comm] at g
    exact h.not_ge g
  refine ⟨hq, by nlinarith, eq, ?_⟩
  have e : A*q < 1/2 := by nlinarith
  unfold A firstFactor blockFactor at e
  rw [mul_right_comm _ q]
  exact e

variable {E V : Type*} [NormedAddCommGroup E] {M : E → E}
  [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]

/-- The spectral radius and the distance at each positive step use the same base. -/
theorem fast_bounds (P : Equiv.Perm V) (hm : ∀ y, M^[m] y = 0)
    (track : Tracks P M C D r s l)
    (hc : 1 ≤ C) (hd : 0 < D) (hr : 0 < r) (hs : 0 < s) (h : threshold m l C D < s) :
    let q := stepFactor m C s
    rate P ≤ q/r ∧ ∀ k : ℕ, 0 < k →
      worst P k ≤ C^(m+3)*D / blockFactor m C * s^(l+3) * (q/r)^k := by
  obtain ⟨hq,hq',scale,_⟩ := step_small hc hd hs h
  have hb : (m+1 : ℝ) * C^(m+1) * (1/s) ≤ stepFactor m C s ^ (m+4) := by
    rw [scale, mul_one_div]
  have small : stepFactor m C s ≤ 1 := by linarith
  refine ⟨rate_of_estimates P hm hq small hr (by positivity : 0 < D*s^(l+2)) hc hb track, ?_⟩
  rintro (_ | k) hk
  · omega
  apply worst_le P _ (by unfold blockFactor; positivity)
  intro a ha
  obtain ⟨u,z,b,hu,he⟩ := track a ha
  refine (tv_of_estimates P hm hq small hr hb b hu a he k).trans (le_of_eq ?_)
  rw [scale, div_div_eq_mul_div, show l+3 = l+2+1 from rfl, pow_succ s (l+2)]
  unfold blockFactor
  ring

/-- Above the threshold the odd construction beats all minimizers from step 46. -/
theorem odd_large (P Q : Equiv.Perm V)
    (hN : (Fintype.card V : ℝ) = 2*r^2) (hr : 2 ≤ r) (hs : 0 < s)
    (track : Tracks P oddMap C D r s 2) (hc : 1 ≤ C) (hd : 0 < D)
    (h : threshold 5 2 C D < s)
    (hQ : Star Q) {a : V} (ha : a ≠ 0) {k : ℕ} (hk : 46 ≤ k) :
    worst P k < tv (diffLaw Q k a) (unifNZ V) := by
  obtain ⟨hq,hq',scale,small⟩ := step_small hc hd hs h
  norm_num at scale small
  exact odd_compare P Q hN hr hs track hc hd hq hq' scale (by norm_num; exact small) hQ ha hk

/-- The power permutation can use a different presentation of the same vector space. -/
theorem even_large {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Module (ZMod 2) K] {j : ℕ} (hK : Fintype.card K = 2^(2*j)) (hj : 1 ≤ j)
    (P : Equiv.Perm V) (Q : Equiv.Perm K) (hs : 0 < s)
    (track : Tracks P evenMap C D (2^j) s 1) (hc : 1 ≤ C) (hd : 0 < D)
    (h : threshold 2 1 C D < s)
    {e : ℕ} (he : ∀ x, Q x = x ^ e)
    (hQ : Contracts Q ((((2 : ℝ)^j + 2) / Fintype.card K) ^ 2))
    {a : K} (ha : a ≠ 0) {k : ℕ} (hk : 25 ≤ k) :
    worst P k < tv (diffLaw Q k a) (unifNZ K) := by
  obtain ⟨hq,hq',scale,small⟩ := step_small hc hd hs h
  norm_num at scale small
  exact even_compare hK hj P Q hs track hc hd hq hq' scale (by norm_num; exact small) he hQ ha hk

end KeyAlternating.Fast
