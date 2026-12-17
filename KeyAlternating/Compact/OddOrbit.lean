import KeyAlternating.Compact.OddOrbitCount

/-!
# Unconditional scale selection by one cutoff

Parseval gives a trace-one scale with initial correlation at most `2s`
in magnitude. A single integer request, rounded to the nearest multiple
of eight, then puts it within four of `s`.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (rank : K ≃ Fin (Fintype.card K)) {s : ℝ}

local notation "r" => (Fintype.card K : ℝ)

include hK hn in
private lemma get_cut (X : K → ℝ) (hx : Sign X) (h₀ : X 0 = 1)
    (flip : ∀ z, X (z+1) = -X z) (hs : 100 ≤ s) (hsq : s^2 = r)
    (small : |∑ z, X z * X z⁻¹| ≤ 2*s) (m : ℤ) (hm : (m.natAbs : ℝ) ≤ s/2) :
    ∃ c : SwitchCut K, c.1 = minus m ∧ #(switchSites rank X c) = m.natAbs := by
  have enough : m.natAbs ≤ #(markers rank X (minus m)) := by
    have h := enough_markers X hK hn rank hx h₀ flip hs hsq small (minus m)
    exact_mod_cast (show (m.natAbs : ℝ) ≤ #(markers rank X (minus m)) by linarith)
  obtain ⟨l,hl,count⟩ := initial_count rank (markers rank X (minus m)) m.natAbs (Fintype.card K)
    (by simpa using enough)
  exact ⟨(minus m,⟨l,Nat.lt_succ_of_le hl⟩),rfl,count⟩

include hK hn in
private lemma tune (X : K → ℝ) (hx : Sign X) (h₀ : X 0 = 1)
    (flip : ∀ z, X (z+1) = -X z) (hs : 100 ≤ s) (hsq : s^2 = r)
    (small : |∑ z, X z * X z⁻¹| ≤ 2*s) :
    ∃ c : SwitchCut K, let S := orbitSwitch rank X c
      (∀ z, S (z+1) = S z + 1) ∧ S 0 = 0 ∧ (#{z | S z ≠ z} : ℝ) ≤ s ∧
      (∀ z, S (S z) = z) ∧ (∀ z, z+1 = partner K z → S z = z) ∧
      |(∑ z, X (S z) * X (S z⁻¹)) - s| ≤ 4 := by
  let W := ∑ z, X z * X z⁻¹
  let m := round ((W-s)/8)
  have hr : |(W-s)/8 - m| ≤ (1:ℝ)/2 := abs_sub_round _
  have hm : (m.natAbs : ℝ) ≤ s/2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_le]
    change |W| ≤ 2*s at small
    constructor <;> linarith only [hs, abs_le.mp small, abs_le.mp hr]
  obtain ⟨c,hc,count⟩ := get_cut hK hn rank X hx h₀ flip hs hsq small m hm
  let B := switchSites rank X c
  have hB : #(endpoints B) = 2*m.natAbs := endpoints_count.trans (by rw [count])
  have fixed (z : K) (h : z+1 = partner K z) : switches B z = z := by
    rw [switches_apply, ite_eq_right]
    exact fun hz => (mem_filter.mp (endpoints_eligible hz)).2.2.2 h
  refine ⟨c, switches_translate B, fixed 0 (by simp [partner_apply]), ?_,
    switches_twice B, fixed, ?_⟩
  · change (#{z | switches B z ≠ z} : ℝ) ≤ s
    rw [switches_support, hB, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · have sign (z : K) (hz : z ∈ endpoints B) : X z * X z⁻¹ = pm c.1 :=
      (mem_filter.mp (endpoints_eligible hz)).2.1
    have delta := switch_delta X flip B _ (fun _ => endpoints_separate) sign
    rw [hB, Nat.cast_mul, Nat.cast_ofNat, hc] at delta
    change |(∑ z, X (switches B z) * X (switches B z⁻¹)) - s| ≤ 4
    rw [delta, abs_le]
    unfold W at hr
    constructor <;> linarith only [abs_le.mp hr, signed_count m]

include hn in
/-- At every sufficiently large width a trace-one word and a single local
cutoff give an involution fixing the shared gaps and the desired correlation. -/
theorem choose_orbit (hs : 100 ≤ s) (hsq : s^2 = r) :
    ∃ (e : K) (c : SwitchCut K), Gold.tr n e = 1 ∧
      let X := phase hK (e^2) id
      let S := orbitSwitch rank X c
      (∀ z, S (z+1) = S z + 1) ∧ S 0 = 0 ∧ (#{z | S z ≠ z} : ℝ) ≤ s ∧
      (∀ z, S (S z) = z) ∧ (∀ z, z+1 = partner K z → S z = z) ∧
      |(∑ z, X (S z) * X (S z⁻¹)) - s| ≤ 4 := by
  obtain ⟨e,he,init⟩ := initial_even hK hn (by linarith : 0 < s) hsq
  have ht : Gold.tr n e = 1 := by
    refine (Gold.tr_eq_zero_or_one hK e).resolve_left ?_
    simpa [traceDual_apply, Gold.trForm, ← sq, Gold.tr_sq hK] using he
  let X := phase hK (e^2) id
  have small : |∑ z, X z * X z⁻¹| ≤ 2*s := by
    change |∑ z, (Even.psi hK (e*z) : ℝ) * Even.psi hK (e*z⁻¹)| ≤ 2*s at init
    refine le_of_eq_of_le (congrArg abs (Eq.symm ?_)) init
    refine Fintype.sum_equiv (frobeniusEquiv K 2).toEquiv _ _ fun z => ?_
    have h (x : K) : X (x^2) = (Even.psi hK (e*x) : ℝ) := by
      simp [X, phase, ← mul_pow, Even.psi, Gold.trForm, Gold.tr_sq hK]
    have sq : (frobeniusEquiv K 2).toEquiv z = z^2 := frobenius_def 2 z
    rw [sq, ← inv_pow, h, h]
  obtain ⟨c,hc⟩ := tune hK hn rank X (phase_abs hK _ id) (by simp [X,phase,Even.psi,chi])
    (scale_flip hK ht) hs hsq small
  exact ⟨e,c,ht,hc⟩

end KeyAlternating.CompactOdd
