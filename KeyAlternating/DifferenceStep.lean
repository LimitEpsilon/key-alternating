import KeyAlternating.Multiplier
import KeyAlternating.Radius

/-!
# The difference update on two words

The tag transition includes the zero difference. Only two tag differences
retain information about the data word.
-/

open Finset
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Difference

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [AddCommGroup I] [Module (ZMod 2) I]

local notation "r" => (Fintype.card X : ℝ)

/-- The last field stores the value at the zero word and zero tag for each bit. -/
structure State (X I : Type*) where
  h : X → I → ℝ
  p : X → I → ℝ
  q : X → I → ℝ
  corner : I → ℝ

def State.read (S : State X I) (a : X) (u : X × X × I) : ℝ :=
  let (w,i,b) := u
  S.h i b + (if i = 0 then S.p w b + (if w = 0 then S.corner b - S.h 0 b else 0) else 0)
    + if i = a then S.q w b else 0

/-- The list sums make the constant part equal to the prescribed average. -/
def State.Valid (S : State X I) : Prop :=
  ∀ b, S.p 0 b = 0 ∧ ∑ w, S.p w b = S.h 0 b ∧ ∑ w, S.q w b = 0

private def dataGap (A : X ≃+ X) (a c w i v x : X) : X :=
  ((multiplier a (v + i)) - (multiplier a v)) * A x +
    ((multiplier a (v + i)) * A w + (if v + i = 0 then c else 0) -
      (if v = 0 then c else 0))

private lemma wordDifference (F : Equiv.Perm X)
    (g : X → I) (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (L : (X × X × I) ≃+ (X × X × I)) (x v : X) (b : I) (w i : X) (j : I) :
    repeated F g A ha c L ((x, v, b) + (w, i, j)) - repeated F g A ha c L (x, v, b) =
      L (F (v + i) - F v, dataGap A a c w i v x, j + (g (v + i) - g v)) := by
  unfold dataGap
  have e (u : X × X × I) : L.toEquiv u = L u := rfl
  simp only [repeated, Equiv.trans_apply, Equiv.coe_fn_mk, e,
    ← map_sub, Prod.mk_add_mk, Prod.mk_sub_mk, map_add, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, true_and]
  constructor
  · ring
  · abel

/-- For distinct tags, a collision forces both multipliers to be one. -/
private lemma collision {a v i : X} (ha : a ≠ 0) (hi : i ≠ 0)
    (h : multiplier a (v + i) = multiplier a v) : multiplier a v = 1 := by
  by_cases hv : v = 0
  · simp [multiplier, hv]
  by_cases hu : v + i = 0
  · rw [← h]
    simp [multiplier, hu]
  simp only [multiplier, ite_eq_right hv, ite_eq_right hu, div_left_inj₀ ha] at h
  exact (hi (add_left_cancel (h.trans (add_zero v).symm))).elim

omit [DecidableEq X] in
/-- With unequal multipliers, the common data word makes the difference uniform. -/
private lemma sum_affine (A : X ≃+ X) {m : X} (hm : m ≠ 0) (t : X) (f : X → ℝ) :
    ∑ x, f (m * A x + t) = ∑ y, f y :=
  Equiv.sum_comp ((A.toEquiv.trans (Equiv.mulLeft₀ m hm)).trans (Equiv.addRight t)) f

variable (F : Equiv.Perm X) (g : X → I)
  (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
  (L : (X × X × I) ≃+ (X × X × I)) (f : X × X × I → ℝ)

/-- The tag and bit transition acts on column functions. -/
def tag (m : X → I → ℝ) (i : X) (b : I) :=
  (∑ v, m (F (v+i) - F v) (b + (g (v+i) - g v))) / r

def mean (j : X) (b : I) := (∑ z, f (L (j,z,b))) / r

lemma tag_zero (m : X → I → ℝ) (b : I) : tag F g m 0 b = m 0 b := by
  have hr : r ≠ 0 := by positivity
  simp [tag, hr]

/-- The two lists account for the equal multipliers at zero and at the repeated tag. -/
def update (a : X) : State X I where
  h i b := r * tag F g (mean L f) i b - if i = 0 then f (L (0,0,b)) else 0
  p w b := if w = 0 then 0 else f (L (0,A w,b))
  q w b := let d := b + (g a - g 0)
           2 * (f (L (F 0 + F a,A w + c,d)) - mean L f (F 0 + F a) d)
  corner b := r * f (L (0,0,b))

theorem update_valid (a : X) : (update F g A c L f a).Valid := by
  have hr : r ≠ 0 := by positivity
  intro b
  refine ⟨by simp [update], ?_, ?_⟩
  · have eq := Equiv.sum_comp A.toEquiv (fun z => f (L (0,z,b)))
    have cut (w : X) : (if w = 0 then 0 else f (L (0,A w,b))) =
        f (L (0,A w,b)) - (if w = 0 then f (L (0,0,b)) else 0) := by
      by_cases h : w = 0 <;> simp [h]
    simp only [update, tag_zero, mean, cut, sum_sub_distrib, sum_ite_eq', mem_univ,
      ite_true, mul_div_cancel₀ _ hr]
    exact congrArg (· - _) eq
  · let d := b + (g a - g 0)
    have eq : ∑ w, f (L (F 0 + F a,A w + c,d)) = ∑ z, f (L (F 0 + F a,z,d)) :=
      Equiv.sum_comp (A.toEquiv.trans (Equiv.addRight c)) (fun z => f (L (F 0 + F a,z,d)))
    simp only [update, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mean, mul_div_cancel₀ _ hr, ← eq, d, sub_self, mul_zero]

private lemma equal_tag (u : X → ℝ) (w : X) (hw : w ≠ 0) (ha : a ≠ 0) :
    ∑ v, u (multiplier a v * A w) = (∑ z, u z) - u 0 + u (A w) := by
  have hw' : A w ≠ 0 := (map_ne_zero_iff A A.injective).mpr hw
  have eq : ∑ v, u (v / a * A w) = ∑ z, u z := by
    simp only [div_eq_mul_inv]
    exact Equiv.sum_comp ((Equiv.mulRight₀ _ (inv_ne_zero ha)).trans
      (Equiv.mulRight₀ _ hw')) u
  have pt (v : X) : u (multiplier a v * A w) =
      u (v / a * A w) + if v = 0 then u (A w) - u 0 else 0 := by
    by_cases h : v = 0 <;> simp [multiplier,h]
  simp only [pt,sum_add_distrib,eq,sum_ite_eq',mem_univ,ite_true]
  ring

private lemma distinct {i v : X} (hi : i ≠ 0) (ha : a ≠ 0)
    (hv : ¬ (i = a ∧ (v = 0 ∨ v = a))) :
    multiplier a (v+i) ≠ multiplier a v := by
  intro h
  have one := collision ha hi h
  have pair (z : X) (hz : multiplier a z = 1) : z = 0 ∨ z = a := by
    by_cases h₀ : z = 0
    · exact .inl h₀
    exact .inr (by simpa [multiplier,h₀,div_eq_iff ha] using hz)
  apply hv
  refine ⟨?_, pair v one⟩
  rcases pair v one with hv'|hv' <;> rcases pair (v+i) (h.trans one) with hu|hu
  · simp [hv',hi] at hu
  · simpa [hv'] using hu
  · rwa [← CharTwo.sub_eq_add,sub_eq_zero,hv',eq_comm] at hu
  · simp [hv',hi] at hu


private def slice (a w i : X) (b : I) (v : X) : ℝ :=
  (∑ x, f (L (F (v+i) - F v, dataGap A a c w i v x,
    b + (g (v+i) - g v)))) / r

private lemma slice_ne (w i : X) (hi : i ≠ 0) (b : I) (v : X)
    (ha : a ≠ 0) :
    let D := f (L (F 0 + F a,A w + c,b + (g a - g 0))) - mean L f (F 0 + F a) (b + (g a - g 0))
    slice F g A c L f a w i b v =
      mean L f (F (v+i) - F v) (b + (g (v+i) - g v)) +
      if i = a then (if v = 0 then D else 0) + (if v = a then D else 0) else 0 := by
  have hr : r ≠ 0 := by positivity
  by_cases h : i = a ∧ (v = 0 ∨ v = a)
  · obtain ⟨rfl,rfl|rfl⟩ := h <;>
      simp [slice,dataGap,multiplier,hi,Ne.symm hi,add_comm (F 0),CharTwo.add_self_eq_zero,
        CharTwo.sub_eq_add,two_sub_eq_add,add_comm (g 0),hr]
  · have eq := distinct hi ha h
    unfold slice dataGap
    rw [sum_affine A (sub_ne_zero.mpr eq) _ (fun z =>
      f (L (F (v+i) - F v,z,b + (g (v+i) - g v))))]
    by_cases hi' : i = a
    · have hv := not_or.mp (fun u => h ⟨hi',u⟩)
      simp [hi',hv.1,hv.2,mean]
    · simp [hi',mean]

variable [Fintype I] [DecidableEq I]

private lemma scaled (ha : a ≠ 0) (w i : X) (b : I) :
    r * ∑ u, kernel (repeated F g A ha c L) (w,i,b) u * f u =
      ∑ v, slice F g A c L f a w i b v := by
  have hr : r ≠ 0 := by positivity
  have hb : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold kernel
  rw [sum_law_mul]
  simp only [Fintype.sum_prod_type, wordDifference F g A ha c L,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul,slice,← sum_div,← mul_sum]
  rw [sum_comm]
  field_simp

/-- The scaled kernel sends every function to a state with the two prescribed list sums. -/
theorem step (ha : a ≠ 0) (w i : X) (b : I) :
    r * ∑ u, kernel (repeated F g A ha c L) (w,i,b) u * f u =
      (update F g A c L f a).read a (w,i,b) := by
  have hr : r ≠ 0 := by positivity
  rw [scaled]
  by_cases hi : i = 0
  · subst i
    simp only [slice,dataGap,add_zero,sub_self,zero_mul,zero_add,
      add_sub_cancel_right,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hr,
      State.read,update,tag_zero,mean,ite_true,ite_eq_right (Ne.symm ha),mul_div_cancel₀ _ hr]
    by_cases hw : w = 0
    · simp [hw]
    rw [equal_tag A (fun z => f (L (0,z,b))) w hw ha]
    simp [hw]
  · simp only [slice_ne F g A c L f w i hi b _ ha,State.read,update,hi,ite_false,
      add_zero,sub_zero,tag,mul_div_cancel₀ _ hr,sum_add_distrib]
    by_cases h : i = a <;> simp [h,sum_add_distrib,two_mul]


/-- The centered matrix gives the same update. The sum and the value at zero stay zero. -/
theorem centered_step [Module (ZMod 2) X] (ha : a ≠ 0)
    (h₀ : f 0 = 0) (hs : ∑ u, f u = 0) :
    let P := repeated F g A ha c L
    let y := (update F g A c L f a).read a
    y 0 = 0 ∧ ∑ u, y u = 0 ∧
      ∀ u, (y u : ℂ) = (r : ℂ) * ∑ v, centered P u v * (f v : ℂ) := by
  intro P y
  have eq (u) : y u = r * ∑ v, kernel P u v * f v := by
    obtain ⟨w,i,b⟩ := u
    exact (step F g A c L f ha w i b).symm
  have hz : y 0 = 0 := by
    rw [eq]
    unfold kernel
    rw [sum_law_mul]
    simp [h₀]
  refine ⟨hz,?_,?_⟩
  · simp only [eq,← mul_sum]
    rw [sum_comm]
    simp only [← sum_mul,sum_kernel_left,one_mul,hs,mul_zero]
  · intro u
    by_cases h : u = 0
    · simp [h,hz,centered]
    have hu : ∑ v, unifNZ _ v * f v = 0 := by
      have pt (v) : unifNZ _ v * f v =
          1 / ((Fintype.card (X × X × I) : ℝ) - 1) * f v := by
        by_cases hv : v = 0 <;> simp [unifNZ,hv,h₀]
      simp only [pt,← mul_sum,hs,mul_zero]
    simp only [eq,centered,Matrix.of_apply,h,ite_false,← Complex.ofReal_mul,
      ← Complex.ofReal_sum,sub_mul,sum_sub_distrib,hu,sub_zero]

end KeyAlternating.Difference
