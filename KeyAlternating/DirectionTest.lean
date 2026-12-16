import KeyAlternating.DirectionChain

/-!
# Testing for one output direction

Each direction has q − 1 nonzero differences, hence uniform probability
1/(q+1). A single entry of the centered direction operator gives a lower
bound on statistical distance for the full difference chain.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

/-- A uniform nonzero difference has a uniform direction. -/
theorem uniform_direction (X : Option K → ℝ) :
    ∑ a, unifNZ (K × K) a * X (direction a) = (∑ u, X u) / (q+1) := by
  let A := (q-1) * X none
  let B := ∑ u, X (some u)
  let Y (x y : K) := if (x,y) = 0 then 0 else X (direction (x,y))
  have row (y : K) : ∑ x, Y x y = B + if y = 0 then A-B else 0 := by
    by_cases hy : y = 0
    · subst y
      have point (x : K) : Y x 0 = X none - if x = 0 then X none else 0 := by
        by_cases h : x = 0 <;> simp [Y, direction, h]
      simp only [point, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        sum_ite_eq', mem_univ, ite_true, A]
      ring
    have e (x : K) : Y x y = X (some (x/y)) := by simp [Y, direction, hy, Prod.mk_eq_zero]
    simp only [e, ite_eq_right hy, add_zero, div_eq_mul_inv]
    exact Equiv.sum_comp (Equiv.mulRight₀ _ (inv_ne_zero hy)) (fun u => X (some u))
  have point (x y : K) : unifNZ (K × K) (x,y) * X (direction (x,y)) = Y x y / (q*q-1) := by
    simp only [unifNZ, Fintype.card_prod, Nat.cast_mul, Y]
    split_ifs <;> ring
  have h : 1 < q := by exact_mod_cast (Fintype.one_lt_card (α := K))
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [point, ← sum_div, row, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true, Fintype.sum_option]
  change (q*B + (A-B))/(q*q-1) = (X none + B)/(q+1)
  rw [div_eq_div_iff (by nlinarith : q*q-1 ≠ 0) (by positivity : q+1 ≠ 0)]
  unfold A
  ring

/-- Centered test for one direction. -/
noncomputable def directionTest (v u : Option K) : ℝ :=
  (if u = v then 1 else 0) - 1/(q+1)

lemma directionTest_centered (v : Option K) : ∑ u, directionTest v u = 0 := by
  simp only [directionTest, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- A centered event test is bounded by statistical distance. -/
lemma directionTest_bound (v : Option K) (μ : K × K → ℝ) (mass : ∑ b, μ b = 1) :
    |∑ b, μ b * directionTest v (direction b)| ≤ tv μ (unifNZ (K × K)) := by
  let U := unifNZ (K × K)
  have uniform : ∑ b, U b = 1 := by
    simpa [U, Fintype.card_option, div_self (by positivity : q+1 ≠ 0)] using
      uniform_direction (K := K) (fun _ => 1)
  have mean : ∑ b, U b * directionTest v (direction b) = 0 := by
    rw [uniform_direction, directionTest_centered, zero_div]
  let Z := fun b => directionTest v (direction b)
  let h := fun b => μ b - U b
  have hz : ∑ b, h b = 0 := by
    simp only [h, sum_sub_distrib, mass, uniform, sub_self]
  have eq : ∑ b, μ b * Z b = ∑ b, h b * Z b := by
    simp only [h, sub_mul, sum_sub_distrib, Z, mean, sub_zero]
  have point (b : K × K) : |2 * (h b * Z b) + (2/(q+1)-1)*h b| = |h b| := by
    unfold Z directionTest
    split_ifs
    · congr 1
      ring
    · rw [show 2 * (h b * ((0:ℝ) - 1/(q+1))) + (2/(q+1)-1)*h b = -h b by ring, abs_neg]
  have bound := abs_sum_le_sum_abs (fun b => 2 * (h b * Z b) + (2/(q+1)-1)*h b) univ
  simp only [point, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at bound
  change |∑ b, μ b * Z b| ≤ 1/2 * ∑ b, |h b|
  rw [eq]
  linarith only [bound]

variable [CharP K 2]

/-- An individual direction entry witnesses a lower bound at every step.
The horizontal start and vertical test are the case a.2 = 0 and v = some 0. -/
theorem direction_lower (f g : Equiv.Perm K) (hf : f 0 = 0)
    (hm : ∀ t x, f (t*x) = f t * f x) (hg : ∀ t, f t = t * g t)
    {κ : K} (hκ : κ ≠ 0) (c : K) {a : K × K} (ha : a ≠ 0) (k : ℕ) (v : Option K) :
    let H := fiberExcess (fun x => x + f x + c)
    |(directionStep H κ)^[k] (directionTest v) (direction a)| ≤
      q^k * tv (diffLaw (perm f hf hκ c) k a) (unifNZ _) := by
  dsimp only
  rw [← direction_law f g hf hm hg hκ c ha k _ (directionTest_centered v), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ q^k)]
  exact mul_le_mul_of_nonneg_left (directionTest_bound v _ (sum_diffLaw _ _ _)) (by positivity)

end KeyAlternating.Homogeneous
