import KeyAlternating.DifferenceStep
import KeyAlternating.Pairing

/-!
# Character tests for the tag transition

The correlation at a fixed difference gives a row of the tag transition.
Orthogonality recovers this correlation from its character sums.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Fast

variable {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (F : Equiv.Perm K) (g : K → I) (b : I)
local notation "r" => (Fintype.card K : ℝ)


/-- A tag sign at a fixed output mask. -/
noncomputable def tagCharacter (i x : K) : ℝ := chi (d b (g x)) * (Even.psi hK (i * F x) : ℝ)

/-- The forward autocorrelation at the chosen difference. -/
noncomputable def forward (e i : K) :=
  ∑ x, tagCharacter d hK F g b i x * tagCharacter d hK F g b i (x+e)

/-- The unnormalized Walsh coefficient of one channel of the tag permutation. -/
noncomputable def tagAmplitude (hK : Fintype.card K = 2^n) (d : I ≃+ Dual (ZMod 2) I)
    (F : Equiv.Perm K) (g : K → I) (b : I) (i j : K) :=
  ∑ v, (chi (d b (g v)) : ℝ) * Even.psi hK (i * F v + j*v)

/-- Walsh squares for the tag permutation in one channel. -/
noncomputable def tagKernel (α j : K) : ℝ :=
  ((∑ v, (chi (d b (g v)) : ℝ) * Even.psi hK (α * F v + j*v)) / r)^2

end KeyAlternating.Fast

namespace KeyAlternating.Difference

open Fast

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
  {n : ℕ} (hX : Fintype.card X = 2^n) (d : I ≃+ Dual (ZMod 2) I)
  (F : Equiv.Perm X) (g : X → I)

local notation "r" => (Fintype.card X : ℝ)

def sign (p : I) (k i : X) (b : I) : ℝ := (chi (d p b) : ℝ) * Even.psi hX (k*i)

/-- Evaluation at one point is the corresponding signed row sum. -/
theorem row (p : I) (k i : X) (b : I) :
    tag F g (sign hX d p k) i b =
      (chi (d p b) : ℝ) * forward d hX F g p i k / r := by
  unfold tag forward
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  simp only [sign,tagCharacter,CharTwo.sub_eq_add,two_sub_eq_add,map_add,chi_add,
    mul_add,Even.psi_add,Int.cast_mul]
  ring

lemma square (p : I) (k j : X) :
    ∑ i, (Even.psi hX (j*i) : ℝ) * forward d hX F g p i k =
      tagAmplitude hX d F g p k j ^ 2 := by
  let u := fun x => (chi (d p (g x)) : ℝ) * Even.psi hX (k * F x + j*x)
  have pt (i v : X) : (Even.psi hX (j*i) : ℝ) *
      (tagCharacter d hX F g p k v * tagCharacter d hX F g p k (v+i)) =
      u v * u (v+i) := by
    have sq : (Even.psi hX (j*v) : ℝ)^2 = 1 := by
      unfold Even.psi chi
      split <;> norm_num
    simp only [u,tagCharacter,mul_add,Even.psi_add,Int.cast_mul]
    linear_combination -(chi (d p (g v)) : ℝ) * chi (d p (g (v+i))) *
      Even.psi hX (k*F v) * Even.psi hX (k*F (v+i)) * Even.psi hX (j*i) * sq
  have eq (v : X) : ∑ i, u (v+i) = ∑ x, u x := Equiv.sum_comp (Equiv.addLeft v) u
  simp only [forward,mul_sum,pt]
  rw [sum_comm]
  simp only [← mul_sum,eq,← sum_mul]
  exact (pow_two _).symm

end KeyAlternating.Difference

namespace KeyAlternating.Fast

variable {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (F : Equiv.Perm K) (g : K → I) (b : I)
local notation "r" => (Fintype.card K : ℝ)


include hn in
/-- The autocorrelation gives the signed row sum, including the zero mask. -/
theorem tag_row_signed (e i : K) :
    ∑ j, tagKernel d hK F g b i j * Even.psi hK (e*j) =
      (∑ x, tagCharacter d hK F g b i x * tagCharacter d hK F g b i (x+e)) / r := by
  have hr : 0 < r := by positivity
  have h := invert (traceDual hK hn).toEquiv (fun x => forward d hK F g b x i) e
  have eq (j : K) :
      transform (traceDual hK hn).toEquiv (fun x => forward d hK F g b x i) j =
        tagAmplitude hK d F g b i j ^ 2 := by
    rw [← Difference.square hK d F g b i j]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have pair (j : K) : chi ((traceDual hK hn).toEquiv j e) = Even.psi hK (e*j) := by
    rw [mul_comm]
    rfl
  simp only [eq, pair] at h
  change ∑ j, (tagAmplitude hK d F g b i j / r)^2 * (Even.psi hK (e*j) : ℝ) =
    forward d hK F g b e i / r
  simp only [div_pow, div_mul_eq_mul_div, ← sum_div, h]
  field_simp

include hn in
/-- The zero shift gives a row sum of one. -/
theorem tagKernel_row (α : K) : ∑ j, tagKernel d hK F g b α j = 1 := by
  have h := tag_row_signed d hK hn F g b 0 α
  have hf (v : K) : tagCharacter d hK F g b α v * tagCharacter d hK F g b α v = 1 := by
    unfold tagCharacter Even.psi chi
    split_ifs <;> norm_num
  have hr : r ≠ 0 := by positivity
  simpa only [zero_mul,show Even.psi hK 0 = 1 by simp [Even.psi,chi], Int.cast_one, mul_one,
    add_zero,hf,sum_const,card_univ,nsmul_eq_mul,div_self hr] using h

end KeyAlternating.Fast
