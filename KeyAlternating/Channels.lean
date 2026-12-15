import KeyAlternating.Pairing

/-!
# The Walsh channels of the permutation with a repeated multiplier

Summing over the last coordinate separates the optional bit channels.
The data sum selects a row. The tag sum gives a single cross term at each nonzero data mask.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

local notation "𝔽" => ZMod 2
variable {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual 𝔽 I)

/-- Summing over the last coordinate forces the two bit masks to agree. -/
lemma bit_sum (u b : I) :
    ∑ w, (chi (d u w + d b w) : ℝ) = if u = b then (Fintype.card I : ℝ) else 0 := by
  have h := sum_chi (d (u+b))
  simp only [show d (u+b) = 0 ↔ u = b by rw [map_eq_zero_iff _ d.injective, ← two_sub_eq_add,
    sub_eq_zero]] at h
  rw [map_add] at h
  exact_mod_cast h

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module 𝔽 K]
  {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
  (F : Equiv.Perm K) (g : K → I) (A : K ≃+ K) {a : K} (ha : a ≠ 0) (c : K)
  (S : (K × K × I) ≃+ (K × K × I))

local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)
local notation "D" => pairDual (traceDual hK hn) (pairDual (traceDual hK hn) d)
local notation "P" => repeated F g A ha c (transposeMap D S)

/-- The contribution from one tag before the sum over data words. -/
noncomputable def tagSign (α z j : K) (b : I) (v : K) : ℝ :=
  chi (d b (g v)) * (Even.psi hK (α * F v + j*v + z*(if v = 0 then c else 0)) : ℝ)

lemma tagSign_sq (α z j : K) (b : I) (v : K) : tagSign d hK F g c α z j b v ^ 2 = 1 := by
  unfold tagSign Even.psi chi
  split_ifs <;> norm_num

include ha in
lemma tagSign_cross (α z j : K) (b : I) :
    tagSign d hK F g c α z j b 0 * tagSign d hK F g c α z j b a =
      (chi (d b (g 0 + g a)) : ℝ) * Even.psi hK (z*c) *
      Even.psi hK (α*(F 0 + F a)) * Even.psi hK (a*j) := by
  simp only [tagSign, ite_true, ite_eq_right ha, mul_zero, add_zero, map_add, chi_add,
    mul_add, Even.psi_add, Int.cast_mul, mul_comm a j]
  ring

lemma pair_symmetric (hd : ∀ i x, d i x = d x i) (i x : K × K × I) :
    D i x = D x i := by
  simp only [pairDual_apply]
  rw [traceDual_symm hK hn i.1, traceDual_symm hK hn i.2.1, hd i.2.2]

lemma walsh_term (hd : ∀ i x, d i x = d x i) (i j : K) (u : I)
    (α z : K) (b : I) (x v : K) (w : I) :
    (chi (D (i,j,u) (x,v,w) + D (S.symm (α,z,b)) (P (x,v,w))) : ℝ) =
      tagSign d hK F g c α z j b v * Even.psi hK (z * (multiplier a v * A x) + i*x) *
      chi (d u w + d b w) := by
  change (chi (D (i,j,u) (x,v,w) + D (S.symm (α,z,b)) (transposeMap D S
    (F v, multiplier a v * A x + (if v = 0 then c else 0), w + g v))) : ℝ) = _
  rw [transpose_apply D (pair_symmetric d hK hn hd), S.apply_symm_apply]
  simp only [pairDual_apply, traceDual_apply, tagSign, Even.psi, map_add,
    chi_add, Int.cast_mul]
  ring

/-- The actual Walsh coefficient of the construction has only one bit channel. -/
theorem walsh_repeated (hd : ∀ i x, d i x = d x i) (i j : K) (u : I)
    (α z : K) (b : I) :
    (walsh P (D (i,j,u)) (D (S.symm (α,z,b))) : ℝ) / (Fintype.card (K × K × I) : ℝ) =
      if u = b then amplitude hK A a z i (tagSign d hK F g c α z j b) else 0 := by
  simp only [walsh, Fintype.sum_prod_type, Int.cast_sum, walsh_term d hK hn F g A ha c S hd,
    ← mul_sum, bit_sum, Fintype.card_prod, Nat.cast_mul]
  by_cases hu : u = b
  · simp only [hu, ite_true, ← sum_mul, amplitude]
    rw [sum_comm]
    field_simp
  · simp [hu]

/-- Walsh squares for the tag permutation in one channel. -/
noncomputable def tagKernel (b : I) (α j : K) : ℝ :=
  ((∑ v, (chi (d b (g v)) : ℝ) * Even.psi hK (α * F v + j*v)) / r)^2

/-- The part of the cross term that depends on the data mask and the channel. -/
noncomputable def tagPhase (a z : K) (b : I) : ℝ :=
  (chi (d b (g 0 + g a)) : ℝ) * Even.psi hK (z*c)

/-- In the order given by `S`, the scaled Walsh step is the formula for entry into the state. -/
theorem advance_repeated (hd : ∀ i x, d i x = d x i) (B : K ≃+ K)
    (adj : ∀ t x, Even.psi hK (t * A x) = Even.psi hK (B t * x))
    (f : K × K × I → ℝ) (α z : K) (b : I) :
    advance (D).toEquiv P r f (S.symm (α,z,b)) =
      maskStep B (fun j => Even.psi hK (a*j)) (tagPhase d hK g c a) (tagKernel d hK F g)
        (fun x => Even.psi hK (x*(F 0 + F a))) (fun i j u => f (i,j,u)) α z b := by
  have hr : 0 < r := by positivity
  have reduce (i j : K) :
      ∑ u, f (i,j,u) * ((walsh P (D (i,j,u)) (D (S.symm (α,z,b))) : ℝ) /
        (Fintype.card (K × K × I) : ℝ))^2 =
        amplitude hK A a z i (tagSign d hK F g c α z j b)^2 * f (i,j,b) := by
    rw [sum_eq_single b]
    · rw [walsh_repeated d hK hn F g A ha c S hd, ite_eq_left rfl, mul_comm]
    · intro u _ hu
      rw [walsh_repeated d hK hn F g A ha c S hd, ite_eq_right hu]
      ring
    · simp
  have coe (i : K × K × I) : (D).toEquiv i = D i := rfl
  simp only [advance, Fintype.sum_prod_type, coe, reduce, maskStep]
  rw [sum_comm]
  split_ifs with hz
  · subst z
    congr 1
    apply sum_congr rfl
    intro j _
    rw [zero_row hK hn A B adj a _ (fun i => f (i,j,b))]
    simp [tagSign, tagKernel]
  rw [eq_div_iff hr.ne', mul_right_comm, ← sq, mul_sum]
  have point (j : K) := nonzero_row hK hn A B adj ha hz (tagSign d hK F g c α z j b)
    (fun i => f (i,j,b)) (tagSign_sq d hK F g c α z j b)
  simp only [point, row, signedRow, sum_add_distrib]
  rw [sum_comm]
  rw [add_assoc (∑ i ∈ univ.erase (0 : K), ∑ x, f (i,x,b))]
  congr 1
  simp only [mul_sum, ← sum_add_distrib, tagPhase]
  apply sum_congr rfl
  intro j _
  have cross := tagSign_cross d hK F g ha c α z j b
  linear_combination 2 * f (B z,j,b) * cross

include hn in
/-- Each row of the tag kernel is a probability distribution. -/
theorem tagKernel_row (b : I) (α : K) : ∑ j, tagKernel d hK F g b α j = 1 := by
  have hr : 0 < r := by positivity
  let f := fun v => (chi (d b (g v)) : ℝ) * Even.psi hK (α * F v)
  have h := autocorrelation hK hn 0 f
  have hf (v : K) : f v * f v = 1 := by
    unfold f Even.psi chi
    split_ifs <;> norm_num
  have h0 : Even.psi hK 0 = 1 := by simp [Even.psi, chi]
  simp only [zero_mul, add_zero, h0, Int.cast_one, mul_one, hf, sum_const, card_univ,
    nsmul_eq_mul] at h
  simp only [tagKernel, div_pow, ← sum_div, Even.psi_add, Int.cast_mul, ← mul_assoc]
  rw [div_eq_iff (by positivity), one_mul, sq]
  simpa only [f, mul_comm] using h

end KeyAlternating.Fast
