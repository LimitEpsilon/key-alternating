import KeyAlternating.Remainder

/-!
# The tests on the two data arrays

The half means use the arrays in their original scale.
The other tests use two entries and a signed sum of the remainder in each bit channel.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (χ : K → ℝ) (s : ℝ)
local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- Return to the original scale and omit the origin. -/
noncomputable def unpack (x : ArraySpace K I) (z : K) (b : I) :=
  if z = 0 then 0 else s * x b z

lemma unpack_coord (hs : 0 < s) (p : K → I → ℝ) (hp : ∀ b, p 0 b = 0) :
    unpack s (arrayCoord s p) = p := by
  funext z b
  by_cases h : z = 0 <;> simp [unpack, arrayCoord, hp, h, mul_div_cancel₀ _ hs.ne']

/-- A signed sum on one channel costs at most the square root of the word count. -/
lemma array_sum_le (x : ArraySpace K I) (b : I) (hs : 0 < s) (hsq : s^2 = r) :
    ∑ i, |x b i| ≤ s*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ)) (fun i => |x b i|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  rw [mul_pow, hsq]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x b) 2

lemma half_bound (hs : 0 < s) (hsq : s^2 = r) (x : ArraySpace K I)
    (hχ : ∀ z, |χ z| ≤ 1) (t : ZMod 2) : |half ℓ χ (unpack s x) t| ≤ 2*‖x‖ := by
  have hr : 0 < r := by positivity
  have hl : 0 < l := by positivity
  have point (z : K) (b : I) : |χ z * unpack s x z b| ≤ s * |x b z| := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hχ z)).trans ?_
    by_cases hz : z = 0
    · simp [unpack,hz]; positivity
    · simp [unpack,hz,abs_mul,abs_of_pos hs]
  rw [half, abs_mul, abs_of_pos (by positivity : 0 < 2/(l*r))]
  have per (b : I) : ∑ z ∈ univ.filter (fun z => ℓ z = t), |χ z * unpack s x z b| ≤ r*‖x‖ := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
      ((sum_le_sum fun z _ => point z b).trans ?_)
    rw [← mul_sum, ← hsq, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (array_sum_le s x b hs hsq) hs.le
  simp only [mul_sum]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun b _ => (abs_sum_le_sum_abs _ _).trans (per b)))) (by positivity)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma remainder_add (x y : DataSpace K I) :
    remainder hK d F g ℓ e bit (x+y) =
      remainder hK d F g ℓ e bit x + remainder hK d F g ℓ e bit y := by
  have eq (b : I) (j : K) : columnData ℓ e bit (x+y) b j =
      columnData ℓ e bit x b j + columnData ℓ e bit y b j := by
    simp [columnData]
    split_ifs <;> ring
  ext b i
  simp only [remainder, WithLp.ofLp_toLp, Pi.add_apply, PiLp.add_apply, residual, eq,
    mul_add, sum_add_distrib, add_div]
  split_ifs <;> ring

/-- Four pairs of half means, two point evaluations per bit and one signed sum per bit. -/
abbrev TestIndex (I : Type*) := (Bool × Bool × ZMod 2) ⊕ (Bool × I) ⊕ I

/-- Only the unsigned means on the first array require subtraction of the global mean. -/
noncomputable def halfTest (x : DataSpace K I) (a : Bool × Bool × ZMod 2) :=
  let p := if a.1 then unpack s x.2 else unpack s x.1
  let w := if a.2.1 then χ else fun _ => (1:ℝ)
  half ℓ w p a.2.2 - (if a.1 = false ∧ a.2.1 = false then
    (half ℓ w p 0 + half ℓ w p 1) / 2 else 0)

lemma halfTest_add (x y : DataSpace K I) (a : Bool × Bool × ZMod 2) :
    halfTest ℓ χ s (x+y) a = halfTest ℓ χ s x a + halfTest ℓ χ s y a := by
  have h (p q : ArraySpace K I) (w : K → ℝ) (t : ZMod 2) :
      half ℓ w (unpack s (p+q)) t = half ℓ w (unpack s p) t + half ℓ w (unpack s q) t := by
    have hh (z : K) (b : I) : unpack s (p+q) z b = unpack s p z b + unpack s q z b := by
      by_cases hz : z = 0 <;> simp [unpack,hz,mul_add]
    simp only [half,hh,sum_add_distrib,mul_add]
  rcases a with ⟨_|_,_|_,t⟩ <;> simp [halfTest, h]; ring

/-- The vector of all tests on the data. -/
noncomputable def tests : DataSpace K I →+ (TestIndex I → ℝ) :=
  AddMonoidHom.mk' (fun x => Sum.elim (halfTest ℓ χ s x)
    (Sum.elim (fun a : Bool × I => s * remainder hK d F g ℓ e bit x a.2 (if a.1 then e else 0))
      (fun b => ∑ i, bitSign ℓ i * remainder hK d F g ℓ e bit x b i))) (by
        intro x y
        funext a
        rcases a with a|a|b <;>
          simp [halfTest_add, remainder_add, mul_add, sum_add_distrib])

lemma halfTest_bound (hs : 0 < s) (hsq : s^2 = r) (hχ : ∀ z, |χ z| ≤ 1)
    (x : DataSpace K I) (a : Bool × Bool × ZMod 2) :
    |halfTest ℓ χ s x a| ≤ 4 * ‖x‖ := by
  let p := if a.1 then x.2 else x.1
  let w := if a.2.1 then χ else fun _ => (1:ℝ)
  have hw (z : K) : |w z| ≤ 1 := by unfold w; split_ifs; exact hχ z; norm_num
  have hp : ‖p‖ ≤ ‖x‖ := by
    rw [Prod.norm_def]
    unfold p
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have eq : (if a.1 then unpack s x.2 else unpack s x.1) = unpack s p := by
    unfold p
    split_ifs <;> rfl
  have h (t : ZMod 2) := (half_bound ℓ w s hs hsq p hw t).trans (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0:ℝ) ≤ 2))
  unfold halfTest
  dsimp only
  rw [eq]
  refine (abs_sub _ _).trans ((add_le_add (h a.2.2) ?_).trans
    (show 2*‖x‖ + 2*‖x‖ ≤ 4*‖x‖ by linarith))
  by_cases ha : a.1 = false ∧ a.2.1 = false
  · rw [ite_eq_left ha, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact ((abs_add_le _ _).trans (add_le_add (h 0) (h 1))).trans (le_of_eq (by ring))
  · rw [ite_eq_right ha, abs_zero]; positivity

/-- The small norm of the remainder compensates for the cost of reading one entry. -/
theorem tests_bound (hs : 0 < s) (hsq : s^2 = r) (hχ : ∀ z, |χ z| ≤ 1)
    {D : ℝ} (hd : 4 ≤ D)
    (small : ∀ x, ‖remainder hK d F g ℓ e bit x‖ ≤ D * (1/s * ‖x‖)) (x : DataSpace K I) :
    ‖tests hK d F g ℓ e bit χ s x‖ ≤ D*‖x‖ := by
  let y := remainder hK d F g ℓ e bit x
  have hy : s*‖y‖ ≤ D*‖x‖ :=
    (mul_le_mul_of_nonneg_left (small x) hs.le).trans (le_of_eq (by field_simp))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  rw [Real.norm_eq_abs]
  rcases a with a | ⟨i,b⟩ | b
  · exact (halfTest_bound ℓ χ s hs hsq hχ x a).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · change |s * y b (if i then e else 0)| ≤ _
    rw [abs_mul, abs_of_pos hs]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) hy
    exact (PiLp.norm_apply_le (y b) _).trans (norm_le_pi_norm y b)
  · change |∑ i, bitSign ℓ i * y b i| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((array_sum_le s y b hs hsq).trans hy))
    apply sum_le_sum
    intro i _
    rw [abs_mul, show |bitSign ℓ i| = 1 by unfold bitSign; split_ifs <;> norm_num, one_mul]

end KeyAlternating.Fast
