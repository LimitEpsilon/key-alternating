import KeyAlternating.DifferenceStep

/-!
# Averaging the exchange

Pair each word with its translate by the trace-one word.
The pair visits both data words at the same output tag.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Difference

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I]
  (ℓ : Dual (ZMod 2) X) (e : X) (he : ℓ e = 1)
  (L : (X × X × I) ≃+ (X × X × I)) (b : I) (B : ZMod 2)
  (hL : ∀ j z, L (j,z,b) = (j + ℓ (j+z) • e, z + (ℓ (j+z) + B) • e,b))

local notation "r" => (Fintype.card X : ℝ)

lemma bit_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by fin_cases u; exact .inl rfl; exact .inr rfl

include he hL in
private lemma pair (f : X × X × I → ℝ) (j : X) :
    ∑ z, f (L (j,z,b)) =
      ∑ i, if ℓ i = ℓ j + B then f (j,i,b) + f (j+e,i,b) else 0 := by
  let U := fun (k : ZMod 2) (i : X) =>
    if ℓ i = ℓ j + B then f (j + k • e,i,b) else 0
  have pt (z : X) : f (L (j,z,b)) = U B z + U (B+1) (z+e) := by
    rw [hL]
    simp only [U,map_add,he]
    generalize ℓ j = u
    generalize ℓ z = v
    rcases bit_cases u with rfl|rfl <;> rcases bit_cases v with rfl|rfl <;> rcases bit_cases B with rfl|rfl <;> simp [CharTwo.add_self_eq_zero]
  simp only [pt,sum_add_distrib]
  rw [show ∑ z, U (B+1) (z+e) = ∑ i, U (B+1) i from
    Equiv.sum_comp (Equiv.addRight e) _, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases bit_cases B with rfl|rfl <;> simp [U,CharTwo.add_self_eq_zero] <;> split <;> ring

include he hL in
/-- For a tag in the kernel, only two entries of each list affect the sum of squares. -/
theorem slice_energy (S : State X I) {a : X} (ha : a ≠ 0) {j : X} (hj : ℓ j = 0)
    (h₀ : B = 0 → S.corner b = 0) :
    ∑ z, S.read a (L (j,z,b)) ^ 2 ≤
      4 * ∑ i, S.h i b ^ 2 + 2 * (S.p j b ^ 2 + S.p (j+e) b ^ 2) +
        2 * (S.q j b ^ 2 + S.q (j+e) b ^ 2) := by
  let bound (w i : X) := 2 * S.h i b ^ 2 + (if i = 0 then 2 * S.p w b ^ 2 else 0) +
    (if i = a then 2 * S.q w b ^ 2 else 0)
  have pt (i w : X) (hi : ℓ i = ℓ j + B) : S.read a (w,i,b) ^ 2 ≤ bound w i := by
    by_cases hz : i = 0
    · subst i
      rw [hj,map_zero,zero_add] at hi
      by_cases hw : w = 0
      · simp [State.read,bound,hw,h₀ hi.symm,Ne.symm ha]
        nlinarith [sq_nonneg (S.h 0 b),sq_nonneg (S.p 0 b)]
      · simp [State.read,bound,hw,Ne.symm ha]
        nlinarith [sq_nonneg (S.h 0 b - S.p w b)]
    by_cases h : i = a
    · simp [State.read,bound,h,ha]
      nlinarith [sq_nonneg (S.h a b - S.q w b)]
    · simp [State.read,bound,h,hz]
      nlinarith [sq_nonneg (S.h i b)]
  rw [pair ℓ e he L b B hL (fun u => S.read a u ^ 2)]
  refine le_trans (b := ∑ i, (bound j i + bound (j+e) i)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    split
    · next h => exact add_le_add (pt i j h) (pt i (j+e) h)
    · unfold bound
      positivity
  · simp [bound,sum_add_distrib,← mul_sum]
    linarith

/-- The two exceptional data words at one tag. -/
def lists (p : X → I → ℝ) (j : X) :=
  if ℓ j = B then p j b + p (j+e) b else 0

def avg (h : X → I → ℝ) := (∑ i, h i b) / r

def contrast (h : X → I → ℝ) := (∑ i, (chi (ℓ i) : ℝ) * h i b) / r

private lemma half (h : X → I → ℝ) (j : X) :
    (∑ i, if ℓ i = ℓ j + B then h i b + h i b else 0) / r =
      avg b h + (chi (ℓ j) : ℝ) * chi B * contrast ℓ b h := by
  unfold avg contrast
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  generalize ℓ i = u
  generalize ℓ j = v
  rcases bit_cases u with rfl|rfl <;> rcases bit_cases v with rfl|rfl <;> rcases bit_cases B with rfl|rfl <;> simp [chi,CharTwo.add_self_eq_zero]


include he hL in
/-- Each list contributes a pair of entries. The corner replaces one entry of the first pair. -/
theorem exchange (S : State X I) {a : X} (ha : ℓ a = 0) (j : X) :
    mean L (S.read a) j b = avg b S.h + (chi (ℓ j) : ℝ) * chi B * contrast ℓ b S.h +
      ((if j = B • e then S.corner b - S.h 0 b else 0) +
        lists ℓ e b B (S.p + S.q) j) / r := by
  let D := S.corner b - S.h 0 b
  let P := S.p j b + S.p (j+e) b
  let Q := S.q j b + S.q (j+e) b
  have pt (i : X) :
      (if ℓ i = ℓ j + B then S.read a (j,i,b) + S.read a (j+e,i,b) else 0) =
      (if ℓ i = ℓ j + B then S.h i b + S.h i b else 0) +
      ((if i = 0 then (if j = B • e then D else 0) + (if ℓ j = B then P else 0) else 0)
        + if i = a then (if ℓ j = B then Q else 0) else 0) := by
    have hz : j+e = 0 ↔ j = e := by rw [← CharTwo.sub_eq_add,sub_eq_zero]
    have hr : ℓ j + B = 0 ↔ ℓ j = B := by rw [← CharTwo.sub_eq_add,sub_eq_zero]
    have h₀ : e ≠ 0 := fun h => by simp [h] at he
    simp only [State.read,hz,P,Q,D]
    by_cases hi : i = 0
    · subst i
      simp only [map_zero, show 0 = ℓ j + B ↔ ℓ j = B from eq_comm.trans hr]
      rcases bit_cases B with rfl|rfl <;> simp only [zero_smul,one_smul,ite_true] <;>
        split_ifs <;> first | ring1 | grind
    by_cases hi' : i = a
    · subst i
      simp only [ha, show 0 = ℓ j + B ↔ ℓ j = B from eq_comm.trans hr]
      simp only [hi,ite_false,ite_true]
      split <;> ring
    simp [hi,hi']
  unfold mean
  rw [pair ℓ e he L b B hL,← half ℓ b B]
  simp only [pt,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,add_div,
    lists,Pi.add_apply,D,P,Q]
  split_ifs <;> ring

end KeyAlternating.Difference
