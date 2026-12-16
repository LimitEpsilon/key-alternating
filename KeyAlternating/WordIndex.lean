import KeyAlternating.Basic

/-!
# A sublinear index for the two-word exponent

Fix a large bound B. If every prime factor of m is at most B, the fixed
index B! works. Otherwise write m = pk with p > B prime. One of k and 3k
works, since p cannot divide both ak − 1 and bk − 1 when 0 < b − a < p.
Taking the least admissible index therefore gives v = o(m).
-/

open Filter

namespace KeyAlternating.Homogeneous

/-- The two factors are odd, so the odd part of m gives the same condition. -/
def Admissible (m v : ℕ) : Prop :=
  1 ≤ v ∧ Nat.Coprime (12*v-1) m ∧ Nat.Coprime (6*v-1) m

private lemma avoids_factors {k v a : ℕ} (hv : 1 ≤ v) (ha : 0 < a)
    (divides : ∀ p, Nat.Prime p → p ∣ k → p ∣ v) : Nat.Coprime (a*v-1) k := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hk bad
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right (divides p hp hk) a) bad
  have : 0 < a*v := by positivity
  rw [show a*v - (a*v-1) = 1 by omega] at h
  exact hp.not_dvd_one h

private lemma incompatible {k a b p : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hb : b < p) (h : p ∣ a*k-1) (h' : p ∣ b*k-1) : False := by
  have eq : a*(b*k-1) - b*(a*k-1) = b-a := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one, mul_left_comm a b k]
    have : b ≤ b*(a*k) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have small := Nat.dvd_sub (dvd_mul_of_dvd_right h' a) (dvd_mul_of_dvd_right h b)
  rw [eq] at small
  have := Nat.le_of_dvd (by omega) small
  omega

private lemma large_factor {k p : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (big : 36 < p) :
    Admissible (p*k) k ∨ Admissible (p*k) (3*k) := by
  have good (v : ℕ) (hv : 1 ≤ v) (hkv : k ∣ v) (a : ℕ) (ha : 0 < a)
      (h : ¬p ∣ a*v-1) : Nat.Coprime (a*v-1) (p*k) :=
    (hp.coprime_iff_not_dvd.mpr h).symm.mul_right
      (avoids_factors hv ha (fun _ _ hd => hd.trans hkv))
  by_cases h : ¬p ∣ 12*k-1 ∧ ¬p ∣ 6*k-1
  · exact Or.inl ⟨hk, good k hk dvd_rfl _ (by decide) h.1,
      good k hk dvd_rfl _ (by decide) h.2⟩
  have other {b : ℕ} (hb : 12 < b) (hb' : b ≤ 36) : ¬p ∣ b*k-1 := by
    intro bad
    exact h ⟨fun h₁ => incompatible hk (by decide) hb (by omega) h₁ bad,
      fun h₂ => incompatible hk (by decide) (by omega) (by omega) h₂ bad⟩
  have good' := good (3*k) (by omega) (dvd_mul_left _ _)
  refine Or.inr ⟨by omega, good' 12 (by decide) ?_, good' 6 (by decide) ?_⟩
  · rw [← mul_assoc]
    exact other (b := 36) (by decide) (by decide)
  · rw [← mul_assoc]
    exact other (b := 18) (by decide) (by decide)

/-- Every fixed multiple of an admissible index eventually fits in the word. -/
theorem small_index (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ v, Admissible m v ∧ a*v ≤ m := by
  let B := 3*a+36
  filter_upwards [eventually_ge_atTop (a * B.factorial), eventually_ge_atTop 1] with m size hm
  by_cases h : ∃ p, Nat.Prime p ∧ p ∣ m ∧ B < p
  · obtain ⟨p,hp,⟨k,rfl⟩,big⟩ := h
    have hk : 0 < k := Nat.pos_of_mul_pos_left hm
    have b : 3*a+36 < p := big
    rcases large_factor hk hp (by omega) with h|h
    · exact ⟨k,h,Nat.mul_le_mul_right k (by omega)⟩
    · exact ⟨3*k,h,by rw [← mul_assoc]; exact Nat.mul_le_mul_right k (by omega)⟩
  have smooth (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ m) : p ∣ B.factorial :=
    Nat.dvd_factorial hp.pos (le_of_not_gt fun e => h ⟨p,hp,hd,e⟩)
  have pos := Nat.factorial_pos B
  exact ⟨B.factorial, ⟨pos,avoids_factors pos (by decide) smooth,
    avoids_factors pos (by decide) smooth⟩,size⟩

/-- The least admissible index, extended by zero when there is none. -/
noncomputable def wordIndex (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ v, Admissible m v then Nat.find h else 0

/-- A single choice of indices works simultaneously for every asymptotic bound. -/
theorem wordIndex_small (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, Admissible m (wordIndex m) ∧ a * wordIndex m ≤ m := by
  classical
  filter_upwards [small_index a] with m h
  obtain ⟨v,hv,le⟩ := h
  have h : ∃ v, Admissible m v := ⟨v,hv⟩
  rw [wordIndex, dite_eq_left h]
  exact ⟨Nat.find_spec h,(Nat.mul_le_mul_left _ (Nat.find_min' h hv)).trans le⟩

end KeyAlternating.Homogeneous
