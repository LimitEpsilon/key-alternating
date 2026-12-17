import KeyAlternating.InverseUpper

/-!
# Choice of the linear map on the data word

This file computes the second moment of a pairing over the coefficients of a polynomial.
The same formula counts the choices that give permutations.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

local notation "r" => (Fintype.card K : ℝ)
local notation "E" => (univ.erase (0 : K))

/-- A polynomial with 3 coefficients gives a binary linear map in characteristic 2. -/
def dataMap (b : K × K × K) (z : K) := b.1*z + b.2.1*z^2 + b.2.2*z^4

/-- The selected mask map can be stored as three field elements. -/
def UsesDataMap (B : K ≃+ K) : Prop := ∃ b : K × K × K, ∀ z, B z = dataMap b z

/-- Each nonzero word has uniform image. -/
lemma uniform_one {z : K} (hz : z ≠ 0) (f : K → ℝ) :
    ∑ b, f (dataMap b z) = r^2 * ∑ t, f t := by
  have e : Function.Injective (fun b : K × K × K => (dataMap b z, b.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    simp [dataMap, hz] at h
    exact Prod.ext h rfl
  let L := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp e)
  change ∑ b, (fun p : K × K × K => f p.1) (L b) = _
  rw [L.sum_comp (fun p => f p.1), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    ← mul_sum, sq]

/-- Two distinct nonzero words have independent uniform images. -/
lemma uniform_two {z w : K} (hz : z ≠ 0) (hw : w ≠ 0) (hne : z ≠ w) (f : K → ℝ) :
    ∑ b, f (dataMap b z) * f (dataMap b w) = r * (∑ t, f t)^2 := by
  have e : Function.Injective (fun b : K × K × K =>
      (dataMap b z, dataMap b w, b.2.2)) := by
    rintro ⟨a,b,c⟩ ⟨d,g,h⟩ he
    obtain ⟨e₁,e₂,rfl⟩ := (show dataMap (a,b,c) z = dataMap (d,g,h) z ∧
      dataMap (a,b,c) w = dataMap (d,g,h) w ∧ c = h by simpa using he)
    simp only [dataMap, add_left_inj] at e₁ e₂
    have hbg : (b-g)*(z-w)*z*w = 0 := by linear_combination w*e₁ - z*e₂
    have eb : b = g := by
      by_contra h
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h)
        (sub_ne_zero.mpr hne)) hz) hw) hbg
    subst g
    simp [hz] at e₁
    simp [e₁]
  let L := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp e)
  change ∑ b, (fun p : K × K × K => f p.1 * f p.2.1) (L b) = _
  rw [L.sum_comp (fun p => f p.1 * f p.2.1), sq, sum_mul_sum]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  simp only [← sum_mul]
  ring

/-- The second moment of the unnormalized pairing separates the means from the variance. -/
theorem second_moment (y f : K → ℝ) :
    ∑ b, (∑ z ∈ E, y z * f (dataMap b z)) ^ 2 =
      r * ((∑ z ∈ E, y z)^2 * (∑ t, f t)^2 +
      (∑ z ∈ E, y z^2) * (r * (∑ t, f t^2) - (∑ t, f t)^2)) := by
  let A := r * (∑ t, f t)^2
  let D := r^2 * (∑ t, f t^2) - A
  have cross (z : K) (hz : z ∈ E) (w : K) (hw : w ∈ E) :
      ∑ b, y z * f (dataMap b z) * (y w * f (dataMap b w)) =
      y z * y w * A + if z = w then y z^2 * D else 0 := by
    simp_rw [mul_mul_mul_comm (y z) _ (y w), ← mul_sum]
    by_cases h : z = w
    · subst w
      have e := uniform_one (ne_of_mem_erase hz) (fun t => f t ^ 2)
      simp only [sq] at e
      rw [e, ite_eq_left rfl]
      unfold D
      simp only [sq]
      ring
    rw [uniform_two (ne_of_mem_erase hz) (ne_of_mem_erase hw) h f, ite_eq_right h, add_zero]
  have row (z : K) (hz : z ∈ E) :
      ∑ w ∈ E, ∑ b, y z * f (dataMap b z) * (y w * f (dataMap b w)) =
        y z * (∑ w ∈ E, y w) * A + y z^2 * D := by
    rw [sum_congr rfl (cross z hz), sum_add_distrib, sum_ite_eq, ite_eq_left hz,
      ← sum_mul, ← mul_sum]
  simp_rw [sq (∑ z ∈ E, _ * _), sum_mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := E)]
  rw [sum_congr rfl row, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
  unfold D A
  ring

/-- The number of nonzero roots of the data map. -/
def roots (b : K × K × K) : ℕ := #{z ∈ E | dataMap b z = 0}

/-- A nonzero choice of coefficients gives at most 3 nonzero roots. -/
lemma roots_le (b : K × K × K) (hb : b ≠ 0) : roots b ≤ 3 := by
  open Polynomial in
    let p : K[X] := C b.1 + C b.2.1 * X + C b.2.2 * X^3
    have hp : p ≠ 0 := by
      intro he
      have h0 := congrArg (fun q : K[X] => q.coeff 0) he
      have h1 := congrArg (fun q : K[X] => q.coeff 1) he
      have h3 := congrArg (fun q : K[X] => q.coeff 3) he
      simp [p, coeff_C] at h0 h1 h3
      exact hb (Prod.ext h0 (Prod.ext h1 h3))
    calc
      roots b ≤ p.roots.toFinset.card := by
        apply card_le_card
        intro z hz
        obtain ⟨hz0,he⟩ := mem_filter.mp hz
        rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
        apply mul_left_cancel₀ (ne_of_mem_erase hz0)
        rw [mul_zero, ← he]
        simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow, dataMap]
        ring
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' _
      _ ≤ 3 := by unfold p; compute_degree!

/-- The first two moments give a lower bound on the number of choices without nonzero roots. -/
theorem many_maps (hK : 4 ≤ Fintype.card K) :
    r^3 ≤ 4 * (#{b : K × K × K | roots b = 0} : ℝ) := by
  let f : K → ℝ := fun x => if x = 0 then 1 else 0
  have count (b : K × K × K) : (roots b : ℝ) = ∑ z ∈ E, f (dataMap b z) := by
    simp [roots, f]
  have card : ((E).card : ℝ) = r - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have first : ∑ b : K × K × K, (roots b : ℝ) = (r-1) * r^2 := by
    simp_rw [count]
    rw [sum_comm, sum_congr rfl (fun z hz => uniform_one (ne_of_mem_erase hz) f)]
    simp [f, Nat.cast_sub Fintype.card_pos]
  have second := second_moment (fun _ : K => 1) f
  have sf : ∑ t, f t^2 = 1 := by simp [f, ite_pow]
  simp only [one_mul, ← count, sf, one_pow, sum_const, nsmul_eq_mul, mul_one, card,
    show ∑ t, f t = 1 by simp [f]] at second
  have hr : 4 ≤ r := by exact_mod_cast hK
  have bound (b : K × K × K) :
      (roots b : ℝ)^2 - 4 * roots b + 3 ≤
        3 * (if roots b = 0 then 1 else 0 : ℝ) + if b = 0 then r^2 else 0 := by
    by_cases hb : b = 0
    · subst b
      have e : (roots (0 : K × K × K) : ℝ) = r - 1 := by simp [roots, dataMap, Nat.cast_sub Fintype.card_pos]
      rw [ite_eq_left rfl, e]
      split_ifs <;> linarith
    · rw [ite_eq_right hb]
      have h := roots_le b hb
      interval_cases roots b <;> norm_num
  have h := sum_le_sum (s := univ) (fun b _ => bound b)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, first, second, sum_const, card_univ,
    nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_boole, sum_ite_eq', ite_eq_left (mem_univ _),
    Fintype.card_prod, Fintype.card_prod] at h
  push_cast at h
  nlinarith [mul_nonneg (show 0 ≤ r-4 by linarith) (sq_nonneg r)]

variable [CharP K 2]

/-- The polynomial gives an additive map. -/
lemma dataMap_add (b : K × K × K) (x y : K) :
    dataMap b (x+y) = dataMap b x + dataMap b y := by
  have e : (x+y)^2 = x^2+y^2 := by
    simpa using add_pow_char_pow x y 2 1
  have f : (x+y)^4 = x^4+y^4 := by
    simpa using add_pow_char_pow x y 2 2
  rw [dataMap, e, f, dataMap, dataMap]
  ring

/-- A choice without nonzero roots gives a linear permutation. -/
noncomputable def dataEquiv (b : K × K × K) (hb : roots b = 0) : K ≃+ K :=
  let L : K →+ K := AddMonoidHom.mk' (dataMap b) (dataMap_add b)
  AddEquiv.ofBijective L (Finite.injective_iff_bijective.mp (by
    intro x y he
    have h : dataMap b (x-y) = 0 := by
      change L (x-y) = 0
      rw [map_sub, he, sub_self]
    by_contra hxy
    have hp : 0 < roots b := Finset.card_pos.mpr
      ⟨x-y, mem_filter.mpr ⟨mem_erase.mpr ⟨sub_ne_zero.mpr hxy, mem_univ _⟩, h⟩⟩
    omega))

/-- Parseval's identity bounds the mean of a column over the choices of offset. -/
theorem offset_square [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (f : K → ℝ) :
    ∑ k, (∑ z, f z * (Even.psi hK (z*k) : ℝ))^2 = r * ∑ z, f z ^ 2 := by
  have cross (z w : K) :
      ∑ k, f z * (Even.psi hK (z*k) : ℝ) * (f w * (Even.psi hK (w*k) : ℝ)) =
      if z = w then r * f z ^ 2 else 0 := by
    simp_rw [mul_mul_mul_comm (f z) _ (f w), ← Int.cast_mul, ← Even.psi_add, ← add_mul,
      ← mul_sum, ← Int.cast_sum, Even.sum_psi_mul hK hn, Even.add_eq_zero_iff_eq']
    by_cases h : z = w <;> simp [h]; ring
  simp_rw [sq (∑ z, _ * _), sum_mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl fun z _ => ?_).trans (mul_sum _ _ _).symm
  rw [sum_comm]
  simp only [cross, sum_ite_eq, mem_univ, ite_true]

variable {J : Type*} [Fintype J]

/-- The sum of squares of all component pairings for one choice of parameters. -/
noncomputable def score (y : J → K → ℝ) (f : J → K → K → ℝ)
    (k : K) (B : K → K) : ℝ :=
  ∑ j, (∑ z ∈ E, y j z * f j k (B z))^2

/-- The mean and the squared norm of each component give a common bound on the score. -/
theorem choose_data (hK : 4 ≤ Fintype.card K) (y : J → K → ℝ) (f : J → K → K → ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j, (∑ z ∈ E, y j z)^2 * (∑ k, (∑ t, f j k t)^2) +
      (∑ z ∈ E, y j z ^ 2) * (r * ∑ k, ∑ t, f j k t ^ 2) ≤ A) :
    ∃ (k : K) (B : K ≃+ K), UsesDataMap B ∧ r^3 * score y f k B ≤ 4 * Fintype.card J * A := by
  let good : Finset (K × K × K) := {b | roots b = 0}
  have upper (j : J) : ∑ k, ∑ b, (∑ z ∈ E, y j z * f j k (dataMap b z))^2 ≤ r * A := by
    simp only [second_moment, ← mul_sum, sum_add_distrib, sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (h j)
    gcongr
    exact sub_le_self _ (by positivity)
  have total : ∑ k, ∑ b ∈ good, score y f k (dataMap b) ≤ Fintype.card J * (r * A) := by
    calc
      _ ≤ ∑ k, ∑ b, score y f k (dataMap b) :=
        sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => by unfold score; positivity
      _ = ∑ j, ∑ k, ∑ b, (∑ z ∈ E, y j z * f j k (dataMap b z))^2 := by
        unfold score
        simp_rw [sum_comm (s := (univ : Finset (K × K × K))) (t := (univ : Finset J))]
        rw [sum_comm]
      _ ≤ ∑ _ : J, r * A := sum_le_sum fun j _ => upper j
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hg : r^3 ≤ 4 * (good.card : ℝ) := many_maps hK
  have hr : 0 < r := by positivity
  have hpos : 0 < (good.card : ℝ) := by linarith [pow_pos hr 3]
  have ne := Finset.card_pos.mp (show 0 < good.card by exact_mod_cast hpos)
  by_contra! bad
  have low : ∑ _ : K, ∑ _ ∈ good, 4 * (Fintype.card J : ℝ) * A <
      ∑ k, ∑ b ∈ good, r^3 * score y f k (dataMap b) := by
    exact sum_lt_sum_of_nonempty univ_nonempty fun k _ =>
      sum_lt_sum_of_nonempty ne fun b hb =>
        bad k (dataEquiv b (mem_filter.mp hb).2) ⟨b,fun _ => rfl⟩
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at low
  have e := mul_le_mul_of_nonneg_left total (pow_nonneg hr.le 3)
  have t := mul_le_mul_of_nonneg_right hg
    (show 0 ≤ (Fintype.card J : ℝ) * (r*A) by positivity)
  linarith only [low,e,t]

/-- The column on the second data component has a sign that depends on the offset. -/
noncomputable def column {n : ℕ} (hK : Fintype.card K = 2^n) (q : Bool)
    (f : K → ℝ) (k z : K) : ℝ :=
  if q then f z * Even.psi hK (z*k) else f z

/-- One choice of offset and linear map makes every normalized pairing small.
Only the tests on the first component need a bound on their mean. -/
theorem small_pairings [Module (ZMod 2) K] {n : ℕ} (hK : Fintype.card K = 2^n)
    (hn : 2 ≤ n) (q : J → Bool) (y f : J → K → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hy : ∀ j, ∑ z ∈ E, y j z ^ 2 ≤ r*C)
    (hf : ∀ j, ∑ t, f j t ^ 2 ≤ r*C)
    (hm : ∀ j, q j = false → (∑ z ∈ E, y j z)^2 ≤ r*C) :
    ∃ (k : K) (B : K ≃+ K), UsesDataMap B ∧ ∀ j,
      ((∑ z ∈ E, y j z * column hK (q j) (f j) k (B z)) / r)^2 ≤
        8 * Fintype.card J * C^2 / r := by
  have hr : 0 < r := by positivity
  have h4 : 4 ≤ Fintype.card K := by
    rw [hK]
    exact Nat.pow_le_pow_right (n := 2) (by decide) hn
  have cs (s : Finset K) (g : K → ℝ) (hg : ∑ z ∈ s, g z^2 ≤ r*C) :
      (∑ z ∈ s, g z)^2 ≤ r * (r*C) := by
    have e := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) g
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at e
    exact e.trans (mul_le_mul (by exact_mod_cast card_le_univ s) hg
      (by positivity) hr.le)
  let F := fun j => column hK (q j) (f j)
  have hsq (j : J) (k t : K) : F j k t ^ 2 = f j t ^ 2 := by
    simp only [F, column, Even.psi_eq]
    split_ifs <;> norm_num
  have avg (j : J) : ∑ k, ∑ t, F j k t ^ 2 ≤ r * (r*C) := by
    simp only [hsq, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf j) hr.le
  have means (j : J) :
      (∑ z ∈ E, y j z)^2 * (∑ k, (∑ t, F j k t)^2) ≤ r^4*C^2 := by
    cases he : q j with
    | false =>
      simp only [F, column, he, Bool.false_eq_true, ite_false, sum_const, card_univ, nsmul_eq_mul]
      have e := mul_le_mul (hm j he) (mul_le_mul_of_nonneg_left (cs univ _ (hf j)) hr.le)
        (by positivity) (by positivity)
      exact e.trans (le_of_eq (by ring))
    | true =>
      simp only [F, column, he, ite_true, offset_square hK (by omega : n ≠ 0)]
      have e := mul_le_mul (cs E _ (hy j)) (mul_le_mul_of_nonneg_left (hf j) hr.le)
        (by positivity) (by positivity)
      exact e.trans (le_of_eq (by ring))
  have budget (j : J) :
      (∑ z ∈ E, y j z)^2 * (∑ k, (∑ t, F j k t)^2) +
      (∑ z ∈ E, y j z ^ 2) * (r * ∑ k, ∑ t, F j k t ^ 2) ≤ 2*r^4*C^2 := by
    refine (add_le_add (means j) (mul_le_mul (hy j)
      (mul_le_mul_of_nonneg_left (avg j) hr.le) (by positivity) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  obtain ⟨k,B,hB,h⟩ := choose_data h4 y F (by positivity) budget
  refine ⟨k,B,hB,fun j => ?_⟩
  have one := single_le_sum (s := univ) (f := fun j =>
    (∑ z ∈ E, y j z * F j k (B z))^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have e := (mul_le_mul_of_nonneg_left one (pow_nonneg hr.le 3)).trans h
  rw [div_pow]
  field_simp
  change (∑ z ∈ E, y j z * F j k (B z)) ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos hr 3)
  exact e.trans (le_of_eq (by ring))

end KeyAlternating.Fast
