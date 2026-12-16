import KeyAlternating.DecayProfile
import KeyAlternating.Minimizers

/-!
# A fixed cutoff for a factor N in both metrics

The slower of the two bounds costs at most r³ up front and gains r^(1/18)
per step. Six blocks of eighteen steps absorb this prefactor, the dimension
factor in the operator norm, and N. One extra step absorbs all constants.
-/

open Filter

namespace KeyAlternating.Fast

variable {r A : ℝ} {l d k : ℕ}

/-- A common threshold suffices for the two decay profiles. -/
def Room (r A : ℝ) : Prop :=
  1 ≤ r ∧ 4*A ≤ r^((18:ℝ)⁻¹) ∧ 4*A*(4*A)^109 ≤ r^((18:ℝ)⁻¹)

/-- The word count eventually exceeds the threshold for any fixed constant. -/
theorem eventually_room (A : ℝ) : ∀ᶠ m : ℕ in atTop, Room (2^m) A := by
  have h := (tendsto_rpow_atTop (by norm_num : 0 < (18:ℝ)⁻¹)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [h.eventually (eventually_ge_atTop (4*A)),
    h.eventually (eventually_ge_atTop (4*A*(4*A)^109))] with m ha hb
  exact ⟨one_le_pow₀ (by norm_num),ha,hb⟩

lemma blocks_small (ha : 0 < A) (room : Room r A) (hk : 109 ≤ k) :
    4*A*r^6 * (4*A / r^((18:ℝ)⁻¹))^k ≤ 1 := by
  obtain ⟨hr,small,big⟩ := room
  let b := r^((18:ℝ)⁻¹)
  have hb : 0 < b := by unfold b; positivity
  have eq : b^18 = r := by
    simpa [b] using Real.rpow_inv_natCast_pow (show 0 ≤ r by linarith) (by decide : 18 ≠ 0)
  have dec := pow_le_pow_of_le_one (by positivity : 0 ≤ 4*A/b)
    ((div_le_one hb).mpr small) hk
  refine (mul_le_mul_of_nonneg_left dec (by positivity : 0 ≤ 4*A*r^6)).trans ?_
  rw [div_pow,← mul_div_assoc,div_le_one (by positivity),show 109 = 18*6+1 by decide,
    pow_succ b, pow_mul b,eq,mul_right_comm]
  exact mul_le_mul_of_nonneg_right big (by positivity) |>.trans_eq (mul_comm _ _)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {P : Equiv.Perm V}
local notation "N" => (Fintype.card V : ℝ)
local notation "H" => (Real.sqrt N)

omit [Module (ZMod 2) V] in
lemma FastMixing.uniform_decay (mix : FastMixing P r l d A) (ha : 0 < A)
    (hl : l ≤ 2) (hd : 1 ≤ d) (hd' : d ≤ 9) (room : Room r A) (hk : 109 ≤ k) :
    4*r^3 * worst P k ≤ (1/(4*r))^k := by
  have hr := room.1
  have hp : 0 < r := by linarith
  have he : r^(((l:ℝ)+3)/2) ≤ r^3 := by
    have hl2 : (l:ℝ) ≤ 2 := by exact_mod_cast hl
    simpa using Real.rpow_le_rpow_of_exponent_le hr
      (show ((l:ℝ)+3)/2 ≤ (↑(3:ℕ):ℝ) by push_cast; linarith)
  have hf : 1+(18:ℝ)⁻¹ ≤ 1+(2*(d:ℝ))⁻¹ := by
    have hd9 : (d:ℝ) ≤ 9 := by exact_mod_cast hd'
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact add_le_add_right (inv_anti₀ (by linarith) (by linarith)) _
  have base : A / r^(1+(2*(d:ℝ))⁻¹) ≤ (4*A / r^((18:ℝ)⁻¹)) * (1/(4*r)) := by
    refine (div_le_div_of_nonneg_left ha.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hr hf)).trans_eq ?_
    rw [Real.rpow_add hp,Real.rpow_one]
    ring
  have bound := (mix.2.2.2 k (by omega)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left he ha.le) (pow_le_pow_left₀ (by positivity) base k)
    (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 4*r^3)).trans ?_
  rw [mul_pow _ (1/(4*r)),← mul_assoc,← mul_assoc,
    show 4*r^3 * (A*r^3) = 4*A*r^6 by ring]
  exact mul_le_of_le_one_left (by positivity) (blocks_small ha room hk)

/-- Both metrics improve by a factor of at least N·2ᵏ against a sufficiently slow competitor. -/
theorem FastMixing.permanent (mix : FastMixing P r l d A) (ha : 0 < A)
    (hl : l ≤ 2) (hd : 1 ≤ d) (hd' : d ≤ 9) (room : Room r A)
    (hN : 3 ≤ Fintype.card V) (size : N ≤ 2*r^2)
    (Q : Equiv.Perm V) (slow : 1/H ≤ rate Q) (hk : 109 ≤ k) :
    N * worst P k ≤ (1/2:ℝ)^k * worst Q k ∧
    N * poweredNorm P k ≤ (1/2:ℝ)^k * poweredNorm Q k := by
  have hr := room.1
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < r := by linarith
  have hw : 0 ≤ worst P k := NNReal.coe_nonneg _
  have hh : H ≤ 2*r := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  have small : 4*r^3 * worst P k ≤ (1/2:ℝ)^k * rate Q ^ k := by
    refine (mix.uniform_decay ha hl hd hd' room hk).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left slow (by norm_num : (0:ℝ) ≤ 1/2))
    field_simp
    linarith
  constructor
  · have b : 2*N ≤ 4*r^3 := by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg r)]
    have lo := mul_le_mul_of_nonneg_left (rate_pow_le_worst Q (show 0 < k by omega))
      (show 0 ≤ (1/2:ℝ)^k by positivity)
    linarith only [small,lo,mul_le_mul_of_nonneg_right b hw]
  · have h : Real.sqrt (2*(N-1)) ≤ 2*r :=
      (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    have op := (poweredNorm_le_worst P (by omega) k).trans (mul_le_mul_of_nonneg_right h hw)
    refine (mul_le_mul_of_nonneg_left op (show 0 ≤ N by positivity)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (show N*(2*r) ≤ 4*r^3 by
      nlinarith [mul_le_mul_of_nonneg_right size hp.le]) hw).trans (small.trans ?_)
    exact mul_le_mul_of_nonneg_left (rate_pow_le_poweredNorm Q hN k) (by positivity)

end KeyAlternating.Fast
