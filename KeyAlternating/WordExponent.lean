import KeyAlternating.Basic

/-!
# A power exponent for the homogeneous construction

The two coprimality tests on the register width bound the common divisors
of the corresponding Mersenne numbers by 3. Computing modulo 18 shows that
the division by 3 in the exponent removes the last possible common factor.
-/

namespace KeyAlternating

/-- The word exponent at parameter v, with L = 12v - 1. -/
def wordExponent (v : ℕ) : ℕ := (2^(12*v-1)+1)/3

variable {v m : ℕ}

private lemma word_power_mod (hv : 1 ≤ v) : 2^(12*v-1) % 18 = 14 := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ v hv ih =>
    rw [show 12*(v+1)-1 = 12*v-1+12 by omega,pow_add,Nat.mul_mod,ih]
    decide

/-- In particular d and d-1 are both prime to 3. -/
lemma wordExponent_mod (hv : 1 ≤ v) : wordExponent v % 6 = 5 := by
  unfold wordExponent
  have := word_power_mod hv
  omega

lemma wordExponent_mul (hv : 1 ≤ v) : 3 * wordExponent v = 2^(12*v-1)+1 := by
  unfold wordExponent
  have := word_power_mod hv
  omega

private lemma coprime_mersenne {a t : ℕ} (hm : 0 < m) (ht : Nat.Coprime t m)
    (ha : a ∣ 2 * (2^(2*t)-1)) (h3 : ¬ 3 ∣ a) : Nat.Coprime a (2^m-1) := by
  have he : Nat.gcd (2*t) m ∣ 2 := by
    have hc := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right (2*t) m) ht.symm
    exact hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  have odd : Odd (2^m-1) := by
    rw [Nat.odd_iff,show m = m-1+1 by omega,pow_succ]
    have hp : 0 < 2^(m-1) := by positivity
    omega
  let g := Nat.gcd a (2^m-1)
  have left : g ∣ a := Nat.gcd_dvd_left _ _
  have right : g ∣ 2^m-1 := Nat.gcd_dvd_right _ _
  have hc := Nat.Coprime.of_dvd_left right (Nat.coprime_two_right.mpr odd)
  have div : g ∣ 2^(2*t)-1 := hc.dvd_of_dvd_mul_left (left.trans ha)
  have h : g ∣ 3 := by
    have hg := Nat.dvd_gcd div right
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
    exact hg.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 he)
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  exact (Nat.Coprime.of_dvd_left left hcop).eq_one_of_dvd h

/-- The exponent and its predecessor are units modulo the field's group order.
The exponent is in the required range when the register width is at least 12v. -/
theorem wordExponent_spec (hv : 1 ≤ v) (hL : Nat.Coprime (12*v-1) m)
    (hT : Nat.Coprime (6*v-1) m) :
    Nat.Coprime (wordExponent v) (2^m-1) ∧
    Nat.Coprime (wordExponent v-1) (2^m-1) ∧
    Odd (wordExponent v) ∧ 1 < wordExponent v ∧
    (12*v ≤ m → wordExponent v < 2^m-1) := by
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega,Nat.coprime_zero_right] at hL
    omega
  have hd := wordExponent_mul hv
  have hr := wordExponent_mod hv
  refine ⟨coprime_mersenne hm hL ?_ (by omega),coprime_mersenne hm hT ?_ (by omega),
    Nat.odd_iff.mpr (by omega),by omega,?_⟩
  · have div : wordExponent v ∣ 2^(12*v-1)+1 := ⟨3,by omega⟩
    refine div.trans (dvd_mul_of_dvd_right ?_ 2)
    rw [Nat.mul_comm 2 (12*v-1),pow_mul]
    refine ⟨2^(12*v-1)-1,?_⟩
    rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul,sq]
    omega
  · rw [show 12*v-1 = 2*(6*v-1)+1 by omega,pow_succ] at hd
    exact ⟨3,by omega⟩
  · intro h
    have bound : 2^(12*v-1) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end KeyAlternating
