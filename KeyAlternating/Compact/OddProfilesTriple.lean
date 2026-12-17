import KeyAlternating.Compact.OddProfilesDefs

/-!
# Counting triples of signs

The indicator of a triple uses the seven nonconstant Walsh characters.
The same estimate is used first on the field and then inside each word class.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

/-- The nonconstant square-free products of three signs. -/
def products (a b c : ℝ) : Fin 7 → ℝ := ![a,b,c,a*b,a*c,b*c,a*b*c]

lemma products_abs {a b c : ℝ} (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1) (i : Fin 7) :
    |products a b c i| = 1 := by
  fin_cases i <;> simp [products, abs_mul, ha, hb, hc]

private lemma indicator_one {x a : ℝ} (hx : |x| = 1) (ha : |a| = 1) :
    2*(if x=a then (1:ℝ) else 0) = 1 + a*x := by
  have h : x^2 = a^2 := by rw [← sq_abs x, ← sq_abs a, hx, ha]
  have sq : a^2 = 1 := by rw [← sq_abs a, ha, one_pow]
  split_ifs with he
  · rw [he]; nlinarith
  · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left he]; nlinarith

private lemma indicator_three {x y z a b c : ℝ} (hx : |x| = 1) (hy : |y| = 1)
    (hz : |z| = 1) (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1) :
    8*(if x=a ∧ y=b ∧ z=c then (1:ℝ) else 0) =
      1 + ∑ i, products a b c i * products x y z i := by
  have eq : 8*(if x=a ∧ y=b ∧ z=c then (1:ℝ) else 0) =
      (2*(if x=a then (1:ℝ) else 0)) * (4*(if y=b ∧ z=c then (1:ℝ) else 0)) := by
    by_cases h : x = a <;> by_cases k : y=b ∧ z=c <;> norm_num [h,k]
  rw [eq, indicator_one hx ha, indicator_pair hy hz hb hc]
  simp [products, Fin.sum_univ_succ]
  ring

/-- Seven small signed sums give eight nearly equal classes. -/
theorem count_triple {K : Type*} (S : Finset K) (A B C : K → ℝ)
    (hA : Sign A) (hB : Sign B) (hC : Sign C) {D : ℝ}
    (h : ∀ i, |∑ x ∈ S, products (A x) (B x) (C x) i| ≤ D) (j k l : Bool) :
    |8*(#{x ∈ S | A x = pm j ∧ B x = pm k ∧ C x = pm l} : ℝ) - #S| ≤ 7*D := by
  let w := products (pm j) (pm k) (pm l)
  let u := fun x => products (A x) (B x) (C x)
  have hw (i) : |w i| = 1 := products_abs (pm_abs _) (pm_abs _) (pm_abs _) i
  have eq := sum_congr (s₁ := S) rfl fun x _ =>
    indicator_three (hA x) (hB x) (hC x) (pm_abs j) (pm_abs k) (pm_abs l)
  simp only [← mul_sum, sum_boole, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at eq
  rw [eq, add_sub_cancel_left, sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have le (i : Fin 7) : |∑ x ∈ S, w i * u x i| ≤ D := by
    rw [← mul_sum, abs_mul, hw, one_mul]
    exact h i
  exact (sum_le_sum (fun i _ => le i)).trans (by simp)

end KeyAlternating.CompactOdd
