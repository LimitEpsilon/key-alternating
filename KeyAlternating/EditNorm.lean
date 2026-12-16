import KeyAlternating.PoweredNorm
import KeyAlternating.Duality

/-!
# Editing a permutation

Changing the permutation on S affects at most twice as many inputs in
each derivative row. Each affected input moves one unit of count.
The inverse permutation changes on the image of S, giving the same
bound on column sums and hence on the one-step operator norm.
-/

open Finset

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (P Q : Equiv.Perm V) (S : Finset V) (same : ∀ x, x ∉ S → P x = Q x)
local notation "N" => (Fintype.card V : ℝ)

include same in
lemma kernel_edit_row (a : V) :
    ∑ b, |kernel P a b - kernel Q a b| ≤ 4*(#S : ℝ)/N := by
  let g := fun (R : Equiv.Perm V) x b => if R (x+a) - R x = b then (1:ℝ) else 0
  let w := fun x => if x ∈ S then (2:ℝ) else 0
  have one (R : Equiv.Perm V) (x : V) : ∑ b, |g R x b| = 1 := by
    simp [g,apply_ite abs]
  have point (x : V) : ∑ b, |g P x b - g Q x b| ≤ w x + w (x+a) := by
    have h := sum_le_sum (s := univ) (fun b _ => abs_sub (g P x b) (g Q x b))
    rw [sum_add_distrib,one,one] at h
    by_cases hx : x ∈ S
    · exact h.trans (by unfold w; split_ifs <;> norm_num)
    by_cases hy : x+a ∈ S
    · exact h.trans (by norm_num [w,hx,hy])
    simp [g,same x hx,same _ hy,w,hx,hy]
  have eq (R : Equiv.Perm V) (b : V) : kernel R a b = (∑ x, g R x b)/N := rfl
  have total : ∑ x, w x = (#S : ℝ) * 2 := by simp [w]
  simp only [eq,← sub_div,abs_div,abs_of_nonneg (show 0 ≤ N by positivity),
    ← sum_div,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun x _ => point x).trans ?_
  rw [sum_add_distrib,show ∑ x, w (x+a) = ∑ x, w x from Equiv.sum_comp (Equiv.addRight a) w,total]
  exact le_of_eq (by ring)

include same in
lemma kernel_edit_col (b : V) :
    ∑ a, |kernel P a b - kernel Q a b| ≤ 4*(#S : ℝ)/N := by
  have inv (y : V) (hy : y ∉ S.map P.toEmbedding) : P.symm y = Q.symm y := by
    have out : P.symm y ∉ S := fun h => hy (mem_map.mpr ⟨_,h,P.apply_symm_apply _⟩)
    exact Q.eq_symm_apply.mpr ((same _ out).symm.trans (P.apply_symm_apply _))
  simpa only [kernel_symm,card_map] using kernel_edit_row P.symm Q.symm _ inv b

omit [AddCommGroup V] [DecidableEq V] in
/-- Weighted Cauchy–Schwarz gives the Schur estimate for the full difference matrix. -/
private lemma edit_schur (A : V → V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (row : ∀ a, ∑ b, |A a b| ≤ c) (col : ∀ b, ∑ a, |A a b| ≤ c) (f : V → ℝ) :
    ∑ b, (∑ a, f a * A a b)^2 ≤ c^2 * ∑ a, f a^2 := by
  have point (b : V) : (∑ a, f a * A a b)^2 ≤ c * ∑ a, f a^2 * |A a b| := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun a => Real.sqrt |A a b|)
      (fun a => |f a| * Real.sqrt |A a b|)
    have eq (a : V) : Real.sqrt |A a b| * (|f a| * Real.sqrt |A a b|) = |f a * A a b| := by
      rw [mul_left_comm,← sq,Real.sq_sqrt (abs_nonneg _),abs_mul]
    simp only [eq,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs] at h
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_right (col b) (by positivity)
  refine (sum_le_sum fun b _ => point b).trans ?_
  rw [← mul_sum,sum_comm,sq c,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum,mul_comm c]
  exact mul_le_mul_of_nonneg_left (row a) (sq_nonneg _)

omit [AddCommGroup V] [DecidableEq V] in
private lemma edit_triangle (u v : V → ℝ) {A B t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hu : ∑ b, u b ^ 2 ≤ A^2 * t) (hv : ∑ b, v b ^ 2 ≤ B^2 * t) :
    ∑ b, (u b + v b)^2 ≤ (A+B)^2 * t := by
  have cross : ∑ b, u b * v b ≤ A*B*t := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ u v).trans ?_
    exact (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq (by ring)
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith only [hu,hv,cross]

include same

lemma poweredNorm_edit_le : poweredNorm P 1 ≤ poweredNorm Q 1 + 4*(#S : ℝ)/N := by
  obtain ⟨hp,hq⟩ := (poweredNorm_one Q).mp le_rfl
  refine (poweredNorm_one P).mpr ⟨by positivity,fun f h0 hs => ?_⟩
  let A := fun a b => kernel P a b - kernel Q a b
  have hd := edit_schur A (by positivity : 0 ≤ 4*(#S : ℝ)/N)
    (kernel_edit_row P Q S same) (kernel_edit_col P Q S same) f
  have eq (b : V) : ∑ a, f a * kernel P a b =
      (∑ a, f a * kernel Q a b) + ∑ a, f a * A a b := by
    simp only [A,mul_sub,sum_sub_distrib,add_sub_cancel]
  simp_rw [eq]
  exact edit_triangle _ _ hp (by positivity) (by positivity) (hq f h0 hs) hd

/-- Editing m inputs changes the one-step norm by at most 4m/N. -/
theorem poweredNorm_edit : |poweredNorm P 1 - poweredNorm Q 1| ≤ 4*(#S : ℝ)/N := by
  rw [abs_le]
  constructor <;> linarith only [poweredNorm_edit_le P Q S same,
    poweredNorm_edit_le Q P S (fun x h => (same x h).symm)]

omit same in
/-- In particular, a single swap changes the norm by at most 8/N. -/
theorem poweredNorm_edit_two (x y : V) (agree : ∀ z, z ≠ x → z ≠ y → P z = Q z) :
    |poweredNorm P 1 - poweredNorm Q 1| ≤ 8/N := by
  have h : ∀ z, z ∉ ({x,y} : Finset V) → P z = Q z := by
    simpa only [mem_insert,mem_singleton,not_or,and_imp] using agree
  refine (poweredNorm_edit P Q _ h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have le : (#({x,y} : Finset V) : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_two (a := x) (b := y))
  linarith

end KeyAlternating
