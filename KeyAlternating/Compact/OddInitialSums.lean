import KeyAlternating.Compact.OddSums

/-!
# Initial grouped sums at odd widths

Each grouped summand changes sign with the bit at its center. Thus it has
zero mean on uniform profiles. The reverse grouping needs a correction at
the two poles of inversion.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

private abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool
private abbrev Test6 := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

private noncomputable def testValue (w : Test6) (a : Six) : ℝ :=
  w (pm a.1) (pm a.2.1) (pm a.2.2.1) (pm a.2.2.2.1) (pm a.2.2.2.2.1) (pm a.2.2.2.2.2)

private lemma test_mean (w : Test6)
    (odd : ∀ a b c t u v, w a b c (-t) u v = -w a b c t u v) :
    ∑ a, testValue w a = 0 := by
  let flip : Six → Six := fun ⟨i,j,k,t,u,v⟩ => (i,j,k,!t,u,v)
  have inv : Function.Involutive flip := by
    rintro ⟨i,j,k,t,u,v⟩
    simp [flip]
  have eq (a : Six) : testValue w (flip a) = -testValue w a := by
    rcases a with ⟨i,j,k,t,u,v⟩
    have h : pm (!t) = -pm t := by cases t <;> norm_num [pm]
    simp only [testValue, flip, h, odd]
  have h : ∑ a, testValue w (flip a) = ∑ a, testValue w a :=
    Equiv.sum_comp inv.toPerm (testValue w)
  simp only [eq, sum_neg_distrib] at h
  linarith only [h]

variable {K : Type*} [Field K] [Fintype K] {X T : K → ℝ} {s : ℝ}

private lemma Profiles.test (h : Profiles X T s) (hx : Sign X) (ht : Sign T) (w : Test6)
    (hw : ∀ i, |testValue w i| ≤ 1)
    (odd : ∀ a b c t u v, w a b c (-t) u v = -w a b c t u v) :
    |∑ z, w (X z) (X z⁻¹) (X (z+1)⁻¹) (T z) (T (z+1)) (T (partner K z))| ≤ 10000*s := by
  classical
  let S := fun a : Six => profile X T a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  have one (z : K) : (∑ i, if z ∈ S i then testValue w i else 0) =
      w (X z) (X z⁻¹) (X (z+1)⁻¹) (T z) (T (z+1)) (T (partner K z)) := by
    obtain ⟨i,hi⟩ := pm_cases (hx z)
    obtain ⟨j,hj⟩ := pm_cases (hx z⁻¹)
    obtain ⟨k,hk⟩ := pm_cases (hx (z+1)⁻¹)
    obtain ⟨t,h₀⟩ := pm_cases (ht z)
    obtain ⟨u,h₁⟩ := pm_cases (ht (z+1))
    obtain ⟨v,h₂⟩ := pm_cases (ht (partner K z))
    rw [sum_eq_single (i,j,k,t,u,v)]
    · simp [S, profile, testValue, hi, hj, hk, h₀, h₁, h₂]
    · rintro ⟨i',j',k',t',u',v'⟩ _ hne
      rw [ite_eq_right]
      simp only [S, profile, mem_filter, mem_univ, true_and, ← hi, ← hj, ← hk,
        ← h₀, ← h₁, ← h₂, pm_eq]
      rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact hne rfl
    · simp
  have bound (i : Six) : |(64*(#(S i) : ℝ) - Fintype.card K)*testValue w i| ≤ 10000*s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw i)).trans (h _ _ _ _ _ _)
  have q := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => bound i)
  have eq (i : Six) : ∑ x, (if x ∈ S i then testValue w i else 0) =
      (#(S i) : ℝ) * testValue w i := by simp
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, test_mean w odd, mul_zero,
    sub_zero, sum_const, card_univ, nsmul_eq_mul, abs_mul] at q
  norm_num [Six] at q
  simp_rw [← one]
  rw [sum_comm]
  simp_rw [eq]
  linarith only [q]

private lemma Profiles.cell (h : Profiles X T s) (hx : Sign X) (ht : Sign T) (i j : Bool) :
    |cellSum X T i j| ≤ 10000*s := by
  refine h.test hx ht (fun a b _ t _ _ => if a = pm i ∧ b = pm j then t else 0) ?_ ?_
  · intro l
    simp only [testValue]
    split_ifs <;> simp [pm_abs]
  · intros
    split_ifs <;> simp

private lemma Profiles.out (h : Profiles X T s) (hx : Sign X) (ht : Sign T) (i : Bool) :
    |outSum X T i| ≤ 10000*s := by
  refine h.test hx ht (fun _ b c t u _ => if b*c = pm i then t*u else 0) ?_ ?_
  · intro l
    simp only [testValue]
    split_ifs <;> simp [abs_mul, pm_abs]
  · intros
    split_ifs <;> simp

private lemma Profiles.reverse_model (h : Profiles X T s) (hx : Sign X) (ht : Sign T)
    (j : Bool) :
    |∑ z, if X z * X (z+1)⁻¹ = pm j then T z * T (partner K z) else 0| ≤ 10000*s := by
  refine h.test hx ht (fun a _ c t _ v => if a*c = pm j then t*v else 0) ?_ ?_
  · intro l
    simp only [testValue]
    split_ifs <;> simp [abs_mul, pm_abs]
  · intros
    split_ifs <;> simp

variable [CharP K 2]

private lemma reverse_error (ht : Sign T) (flip : ∀ z, X (z+1) = -X z) (j : Bool) :
    |inSum X T j -
      ∑ z, if X z * X (z+1)⁻¹ = pm j then T z * T (partner K z) else 0| ≤ 2 := by
  classical
  let A (z : K) := if -(X z * X (partner K z)) = pm j then T z * T (partner K z) else 0
  let B (z : K) := if X z * X (z+1)⁻¹ = pm j then T z * T (partner K z) else 0
  have small (z : K) : |A z - B z| ≤ 1 := by
    unfold A B
    split_ifs <;> simp [abs_mul, ht _]
  have point (z : K) : |A z - B z| ≤
      (if z=0 then (1:ℝ) else 0) + (if z=1 then (1:ℝ) else 0) := by
    by_cases h₀ : z = 0
    · simpa [h₀] using small z
    by_cases h₁ : z = 1
    · simpa [h₁] using small z
    have eq : A z = B z := by simp [A, B, partner_eq h₀ h₁, flip]
    simp [eq, h₀, h₁]
  change |(∑ z, A z) - ∑ z, B z| ≤ _
  rw [← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => point z))).trans ?_
  norm_num [sum_add_distrib]

/-- The four word groups and both pairs of edge groups start at square-root scale. -/
theorem Profiles.initial_sums (h : Profiles X T s) (hx : Sign X) (ht : Sign T)
    (flip : ∀ z, X (z+1) = -X z) (hs : 1 ≤ s) :
    (∀ i j, |cellSum X T i j| ≤ 100000*s) ∧ (∀ i, |outSum X T i| ≤ 100000*s) ∧
    (∀ j, |inSum X T j| ≤ 100000*s) := by
  refine ⟨fun i j => (h.cell hx ht i j).trans (by linarith),
    fun i => (h.out hx ht i).trans (by linarith), fun j => ?_⟩
  rw [abs_le]
  constructor <;> linarith only [hs, abs_le.mp (h.reverse_model hx ht j),
    abs_le.mp (reverse_error ht flip j)]

end KeyAlternating.CompactOdd
