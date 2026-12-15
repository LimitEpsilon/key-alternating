import KeyAlternating.TagNorm

/-!
# Splitting classes by two signs

Parseval bounds the sum of squares of a sign sum over a class.
A common coefficient makes all three sign sums small on each class.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

/-- Each value has at most sixteen preimages. -/
def Few (f : K → K) := ∀ t, #{x | f x = t} ≤ 16

noncomputable def bias (S : Finset K) (f : K → K) (a : K) : ℝ :=
  ∑ x ∈ S, (Even.psi hK (a*f x) : ℝ)

include hn in
lemma bias_energy (S : Finset K) (f : K → K) (hf : Few f) :
    ∑ a, bias hK S f a ^ 2 ≤ 16*r^2 := by
  let g := fun t => (#{x ∈ S | f x = t} : ℝ)
  have eq (a : K) : bias hK S f a = wordTransform hK g a := by
    simp only [wordTransform,g, ← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp [bias]
  have bound (t : K) : g t ^ 2 ≤ 16 * g t := by
    have h : g t ≤ 16 := by
      unfold g
      exact_mod_cast (card_le_card (filter_subset_filter (fun x => f x = t)
        (subset_univ S))).trans (hf t)
    rw [sq]
    exact mul_le_mul_of_nonneg_right h (by unfold g; positivity)
  have total : ∑ t, g t = (#S:ℝ) := by
    simp only [g, ← sum_boole]
    rw [sum_comm]
    simp
  simp_rw [eq]
  rw [word_energy hK hn]
  have h := sum_le_sum (fun t (_ : t ∈ univ) => bound t)
  rw [← mul_sum,total] at h
  have le : (#S:ℝ) ≤ r := by exact_mod_cast card_le_univ S
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (by linarith : 16*(#S:ℝ) ≤ 16*r))
    (show 0 ≤ r by positivity)]

variable {J : Type*} [Fintype J] (S : J → Finset K) (p q : J → K → K)

/-- The three sums control all four classes of a pair of signs. -/
noncomputable def cost (j : J) (a : K) :=
  bias hK (S j) (p j) a ^ 2 + bias hK (S j) (q j) a ^ 2 +
    bias hK (S j) (p j + q j) a ^ 2

include hn in
theorem choose_split (hJ : Fintype.card J ≤ 16) (hr : 2 ≤ r)
    (hp : ∀ j, Few (p j)) (hq : ∀ j, Few (q j)) (hpq : ∀ j, Few (p j + q j)) :
    ∃ a : K, a ≠ 0 ∧ ∀ j, cost hK S p q j a ≤ 1600*r := by
  have pos (j : J) (a : K) : 0 ≤ cost hK S p q j a := by unfold cost; positivity
  have each (j : J) : ∑ a, cost hK S p q j a ≤ 48*r^2 := by
    simp only [cost,sum_add_distrib]
    linarith [bias_energy hK hn (S j) _ (hp j), bias_energy hK hn (S j) _ (hq j),
      bias_energy hK hn (S j) _ (hpq j)]
  let T := univ.erase (0 : K)
  have card : (#T:ℝ) = r-1 := by
    simp [T, Nat.cast_sub Fintype.card_pos]
  by_contra! bad
  have lo (a : K) (ha : a ∈ T) : 1600*r ≤ ∑ j, cost hK S p q j a := by
    obtain ⟨j,hj⟩ := bad a (ne_of_mem_erase ha)
    exact hj.le.trans (single_le_sum (fun i _ => pos i a) (mem_univ _))
  have h := (sum_le_sum lo).trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun a _ _ => sum_nonneg (fun i _ => pos i a)))
  rw [sum_const, nsmul_eq_mul, card, sum_comm] at h
  have hi := h.trans (sum_le_sum (fun j _ => each j))
  rw [sum_const,card_univ,nsmul_eq_mul] at hi
  have hj : (Fintype.card J:ℝ) ≤ 16 := by exact_mod_cast hJ
  nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg r)]

/-- Restrict a class to prescribed values of two signs. -/
noncomputable def splitPair (T : Finset K) (f g : K → ℝ) (u v : ℝ) :=
  T.filter fun x => f x = u ∧ g x = v

noncomputable def phase (a : K) (f : K → K) (x : K) : ℝ :=
  Even.psi hK (a*f x)

lemma phase_abs (a : K) (f : K → K) (x : K) : |phase hK a f x| = 1 := by
  unfold phase Even.psi chi
  split_ifs <;> norm_num

lemma indicator_pair {a b u v : ℝ} (ha : |a| = 1) (hb : |b| = 1)
    (hu : |u| = 1) (hv : |v| = 1) :
    4*(if a=u ∧ b=v then (1:ℝ) else 0) = 1 + u*a + v*b + u*v*(a*b) := by
  have one {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) :
      1 + y*x = if x=y then 2 else 0 := by
    have hh : x^2 = y^2 := by rw [← sq_abs x, ← sq_abs y,hx,hy]
    have sq : y^2 = 1 := by rw [← sq_abs y,hy,one_pow]
    split_ifs with h
    · rw [h]; nlinarith
    · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left h]; nlinarith
  rw [show 1+u*a+v*b+u*v*(a*b) = (1+u*a)*(1+v*b) by ring,one ha hu,one hb hv]
  split_ifs <;> simp_all
  norm_num

lemma split_size {s : ℝ} (hs : 0 < s) (hsq : s^2 = r)
    {j : J} {a : K} (h : cost hK S p q j a ≤ 1600*r)
    {u v : ℝ} (hu : |u| = 1) (hv : |v| = 1) :
    |4*(#(splitPair (S j) (phase hK a (p j)) (phase hK a (q j)) u v) : ℝ) - #(S j)| ≤
      120*s := by
  have eq (x : K) : phase hK a (p j) x * phase hK a (q j) x =
      phase hK a (p j + q j) x := by
    simp only [phase, Pi.add_apply,mul_add,Even.psi_add,Int.cast_mul]
  have h₀ := sum_congr (s₁ := S j) rfl (fun x _ => indicator_pair
    (phase_abs hK a (p j) x) (phase_abs hK a (q j) x) hu hv)
  simp only [eq, ← mul_sum, sum_boole, sum_add_distrib, sum_const,nsmul_eq_mul,mul_one] at h₀
  unfold splitPair
  rw [h₀]
  unfold phase
  unfold cost bias at h
  have est {x y z : ℝ} (h : x^2+y^2+z^2 ≤ 1600*r) :
      |(#(S j):ℝ)+u*x+v*y+u*v*z-#(S j)| ≤ 120*s := by
    have hx : |u*x| ≤ 40*s := by
      rw [abs_mul,hu,one_mul]
      exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg y,sq_nonneg z]) (by positivity)
    have hy : |v*y| ≤ 40*s := by
      rw [abs_mul,hv,one_mul]
      exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg x,sq_nonneg z]) (by positivity)
    have hz : |u*v*z| ≤ 40*s := by
      rw [abs_mul,abs_mul,hu,hv,one_mul,one_mul]
      exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg y,sq_nonneg x]) (by positivity)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx, abs_le.mp hy, abs_le.mp hz]
  exact est h

end KeyAlternating.Fast
