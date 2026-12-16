import KeyAlternating.Homogeneous
import KeyAlternating.InitialTag

/-!
# The inverse-square parameters for odd word sizes

For odd m > 1 the trace kernel contains a nonzero element. Translating by
one and taking the unique cube root gives a parameter a ≠ 1 with Tr(a³) = 1.
The other factor of the cubic would force a³ to be a sum of a square and
its square root, which has trace zero.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The power d = −2 permutes every finite field of characteristic two. -/
noncomputable def inverseSquare (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Equiv.Perm K := (Fast.squareOrder K).trans (Equiv.inv K)

lemma inverseSquare_apply (x : K) : inverseSquare K x = x ^ (-2 : ℤ) := by
  change (x^2)⁻¹ = _
  norm_num

lemma inverseSquare_zero : inverseSquare K 0 = 0 := by
  rw [inverseSquare_apply]
  norm_num

variable [DecidableEq K] {m : ℕ} (hK : Fintype.card K = 2^m) (hm : Odd m)

/-- At odd word sizes d − 1 = −3 also gives a permutation. -/
noncomputable def inverseCube : Equiv.Perm K :=
  (Gold.goldPerm hK hm (Nat.gcd_one_left m)).trans (Equiv.inv K)

lemma inverseCube_apply (x : K) : inverseCube hK hm x = x ^ (-3 : ℤ) := by
  change (x^3)⁻¹ = _
  norm_num

include hK hm

/-- Choose a nonzero trace-zero value and translate it by one before taking a cube root. -/
theorem exists_cube_trace_one (large : 1 < m) :
    ∃ a : K, a ≠ 1 ∧ Gold.tr m (a^3) = 1 := by
  have size : 1 < #{y : K | Gold.tr m y = 0} := by
    have card := Gold.card_ker_tr hK hm
    have gt := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) large
    omega
  obtain ⟨y,hy,hy0⟩ := exists_mem_ne size 0
  obtain ⟨a,ha⟩ := (Gold.goldPerm hK hm (Nat.gcd_one_left m)).surjective (y+1)
  change a^3 = y+1 at ha
  refine ⟨a, ?_, ?_⟩
  · rintro rfl
    exact hy0 (by simpa using ha.symm)
  · rw [ha, Gold.tr_add, (mem_filter.mp hy).2, Gold.tr_one hm, zero_add]

/-- Clearing denominators gives a linear factor and a quadratic with no roots.
The zero input is excluded separately using injectivity of cubing. -/
theorem inverseSquare_zero_iff {a : K} (ha : a ≠ 1) (ht : Gold.tr m (a^3) = 1) (x : K) :
    x + x ^ (-2 : ℤ) + (a + a ^ (-2 : ℤ)) = 0 ↔ x = a := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [Gold.tr_zero] at ht
  constructor
  · intro hx
    norm_num at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [zero_pow (by decide : 2 ≠ 0), inv_zero, zero_add, Even.add_eq_zero_iff_eq'] at hx
      apply ha
      apply Gold.gold_injective hK hm (Nat.gcd_one_left m)
      change a^3 = (1 : K)^3
      rw [one_pow, pow_succ']
      exact (congrArg (· * a^2) hx).trans (inv_mul_cancel₀ (pow_ne_zero 2 ha0))
    have fac : (x+a) * ((a^2*x)^2 + a^2*x + a^3) = 0 := by
      calc
        _ = (x + (x^2)⁻¹ + (a + (a^2)⁻¹)) * (a^4*x^2) + (a^3*x + a^3*x) := by
          field_simp
          ring
        _ = 0 := by rw [hx,zero_mul,Gold.add_self,zero_add]
    rcases mul_eq_zero.mp fac with h|h
    · exact (Even.add_eq_zero_iff_eq' _ _).mp h
    · have eq := congrArg (Gold.tr m) h
      rw [Gold.tr_add, Gold.tr_add, Gold.tr_sq hK, Gold.add_self, zero_add, ht, Gold.tr_zero] at eq
      exact (one_ne_zero eq).elim
  · rintro rfl
    exact Gold.add_self _

/-- The family parameter c = a + a⁻² gives a singleton zero fiber. -/
theorem inverseSquare_parameters (large : 1 < m) :
    ∃ a : K, a ≠ 1 ∧ Gold.tr m (a^3) = 1 ∧
      ∀ x : K, x + x ^ (-2 : ℤ) + (a + a ^ (-2 : ℤ)) = 0 ↔ x = a := by
  obtain ⟨a,ha,ht⟩ := exists_cube_trace_one hK hm large
  exact ⟨a,ha,ht,inverseSquare_zero_iff hK hm ha ht⟩

/-- With the selected c the inverse-square two-word permutation has norm one
for every nonzero first-word multiplier. -/
theorem inverseSquare_family [Module (ZMod 2) K] (large : 1 < m) {κ : K} (hκ : κ ≠ 0) :
    ∃ a : K, a ≠ 1 ∧ Gold.tr m (a^3) = 1 ∧
      (∀ x : K, x + x ^ (-2 : ℤ) + (a + a ^ (-2 : ℤ)) = 0 ↔ x = a) ∧
      poweredNorm (perm (inverseSquare K) inverseSquare_zero hκ (a + a ^ (-2 : ℤ))) 1 = 1 := by
  obtain ⟨a,ha,ht,hz⟩ := inverseSquare_parameters hK hm large
  exact ⟨a,ha,ht,hz,norm_one _ _ _ _⟩

end KeyAlternating.Homogeneous
