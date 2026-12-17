import KeyAlternating.Direct.Step
import KeyAlternating.Compact.OddTransferTargets

/-!
# Character tests on the tag transition

The bit sum separates the channels. In one channel the two independent
tags give the square of a single sign sum.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Direct

open Fast

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
  {n : ℕ} (hX : Fintype.card X = 2^n) (d : I ≃+ Dual (ZMod 2) I)
  (F : Equiv.Perm X) (g : X → I)

local notation "r" => (Fintype.card X : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- The inner product includes the zero difference. -/
def dot (f h : X → I → ℝ) := (∑ i, ∑ b, f i b * h i b) / (r*l)

def sign (p : I) (k i : X) (b : I) : ℝ := (chi (d p b) : ℝ) * Even.psi hX (k*i)

def point (j : X) (c : I) (i : X) (b : I) : ℝ :=
  if i = j then (if b = c then 1 else 0) else 0

/-- The inverse tag permutation gives the transpose transition. -/
theorem transpose (f h : X → I → ℝ) :
    dot f (tag F g h) = dot (tag F.symm (g ∘ F.symm) f) h := by
  have swap (u : X → I → X → ℝ) :
      ∑ i, ∑ b, ∑ v, u i b v = ∑ v, ∑ i, ∑ b, u i b v := by
    simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset X))]
    rw [sum_comm]
  simp only [dot, tag, ← mul_div_assoc, div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul]
  congr 2
  rw [swap, swap (fun i b v => f (F.symm (v+i) - F.symm v)
    (b + ((g ∘ F.symm) (v+i) - (g ∘ F.symm) v)) * h i b)]
  refine Fintype.sum_equiv F _ _ fun v => ?_
  let E := ((Equiv.addLeft v).trans F).trans (Equiv.subRight (F v))
  refine Fintype.sum_equiv E _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.addRight (g (v+i) - g v)) _ _ fun b => ?_
  have eq : E i = F (v+i) - F v := rfl
  simp [eq,add_sub_cancel_left,add_comm (F v),add_assoc,
    two_add_self]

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

theorem column (p : I) (k i : X) (b : I) :
    dot (sign hX d p k) (tag F g (point i b)) =
      ((chi (d p b) : ℝ) * backward d hX F g p i k / r) / (r*l) := by
  rw [transpose]
  simp only [dot,point,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,
    ← ite_sum_zero, row, backward]

private lemma square (p : I) (k j : X) :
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

/-- Equal bit masks give a squared amplitude. Different masks give zero. -/
theorem moment (p q : I) (j k : X) :
    dot (sign hX d p j) (tag F g (sign hX d q k)) =
      if p = q then (tagAmplitude hX d F g q k j / r)^2 else 0 := by
  have hr : r ≠ 0 := by positivity
  have hl : l ≠ 0 := by positivity
  have pt (i : X) (b : I) :
      sign hX d p j i b * tag F g (sign hX d q k) i b =
        (chi (d p b + d q b) : ℝ) *
          ((Even.psi hX (j*i) : ℝ) * forward d hX F g q i k) / r := by
    rw [row,sign,chi_add,Int.cast_mul]
    ring
  simp only [dot,pt,← sum_div,← sum_mul,bit_sum,← mul_sum,square]
  split <;> field_simp
  ring

variable {F g} {e : X} {b : I} {s D : ℝ}

/-- A shared gap flips the bit and cannot return to the same point. -/
theorem no_return (H : CompactOdd.Targets hX d F g e b s D) :
    tag F g (point e b) e b = 0 := by
  unfold tag
  suffices ∀ v, point e b (F (v+e) - F v) (b + (g (v+e) - g v)) = 0 by
    simp [this]
  intro v
  unfold point
  split_ifs with h k
  · rw [CharTwo.sub_eq_add, add_comm] at h
    have flip := H.flip v h
    rw [add_eq_left, two_sub_eq_add, add_comm] at k
    simp [k] at flip
  all_goals rfl


/-- The three signs in order are the bit, the word and their product. -/
inductive Mode where
  | bit | word | both
  deriving DecidableEq

open Mode

def mask (b : I) : Mode → I
  | word => 0
  | _ => b

def freq (e : X) : Mode → X
  | bit => 0
  | _ => e

def phi (e : X) (b : I) (i : Mode) := sign hX d (mask b i) (freq e i)

def coeff (i j : Mode) : ℝ := if (i = word ↔ j = word) then 1 else 0

def outVal (i : Mode) : ℝ := if i = word then 1 else -1

def inVal : Mode → ℝ
  | bit => -1/2
  | word => 1
  | both => 1/2

theorem even_test (hs : 1 ≤ s) (hsq : s^2 = r)
    (h : |tagAmplitude hX d F g 0 e e - s| ≤ D) :
    |r * dot (sign hX d 0 e) (tag F g (sign hX d 0 e)) - 1| ≤ D*(2+D)/s := by
  rw [moment,ite_eq_left rfl,← hsq]
  exact scaled_entry hs h

/-- Entrywise bounds with the tolerance of the sign sums. -/
theorem tests (H : CompactOdd.Targets hX d F g e b s D)
    (hb : d b b = 1) (hs : 1 ≤ s) (hsq : s^2 = r) (i j : Mode) :
    let P := phi hX d e b
    |r * dot (P i) (tag F g (P j)) - coeff i j| ≤ D*(2+D)/s ∧
    |s * tag F g (P i) e b - outVal i| ≤ D/s ∧
    |s * tag F.symm (g ∘ F.symm) (P i) e b - inVal i| ≤ D/s := by
  have hp : 0 < s := by linarith
  have hd : 0 ≤ D := (abs_nonneg _).trans H.entry₀
  have ne : b ≠ 0 := by intro h; simp [h] at hb
  have amp (p : I) (k t : X) (h : |tagAmplitude hX d F g p t k - s| ≤ D) :
      |r * (tagAmplitude hX d F g p t k / r)^2 - 1| ≤ D*(2+D)/s := by
    rw [← hsq]
    exact scaled_entry hs h
  have scale (a v : ℝ) (h : |a - s*v| ≤ D) : |s * (a / r) - v| ≤ D/s := by
    rw [← hsq,show s*(a/s^2) - v = (a - s*v)/s by field_simp,
      abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right h hp.le
  dsimp only [phi]
  refine ⟨?_,?_,?_⟩
  · rw [moment]
    cases i <;> cases j <;> simp [freq,mask,coeff,ne,Ne.symm ne] <;>
      first | exact amp _ _ _ H.entry₀ | exact amp _ _ _ (H.entry₁ _ (by simp) _ (by simp))
            | positivity
  · rw [row]
    apply scale
    cases i <;> simp [mask,freq,hb,chi,outVal,abs_sub_comm] <;>
      first | simpa [abs_sub_comm] using H.row₀
            | rw [← abs_neg]; simp; rw [add_comm, ← sub_eq_add_neg]; first | exact H.row₁ 0 (.inl rfl) | exact H.row₁ e (.inr rfl)
  · rw [row]
    apply scale
    change |(chi (d (mask b i) b) : ℝ) * backward d hX F g (mask b i) e (freq e i)
      - s * inVal i| ≤ D
    cases i
    · simpa [mask,freq,hb,chi,inVal,div_eq_mul_inv,sub_eq_add_neg,add_comm] using
        (show |-(backward d hX F g b e 0 - s/2)| ≤ D by rw [abs_neg]; exact H.col₁)
    · simpa [mask,freq,chi,inVal] using H.col₀
    · simpa [mask,freq,hb,chi,inVal,div_eq_mul_inv,sub_eq_add_neg,add_comm] using
        (show |-(backward d hX F g b e e + s/2)| ≤ D by rw [abs_neg]; exact H.col₂)

end KeyAlternating.Direct
