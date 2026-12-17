import KeyAlternating.DifferenceCoordinates

/-!
# Reading the scalar update

The list terms enter through point evaluations and three inner products.
The remaining terms use only the character tests and the corner.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Difference

open Fast Mode

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
  {n : ℕ} (hX : Fintype.card X = 2^n) (hn : n ≠ 0)
  (F : Equiv.Perm X) (g : X → I)

local notation "r" => (Fintype.card X : ℝ)

lemma fixed (b : I) : tag F g (point 0 b) = point 0 b := by
  funext i c
  by_cases hi : i = 0
  · rw [hi,tag_zero]
  have ne (v : X) : F (v+i) - F v ≠ 0 := sub_ne_zero.mpr (F.injective.ne (by simp [hi]))
  simp [tag,point,ne,hi]

lemma tag_add (u v : X → I → ℝ) :
    tag F g (fun i b => u i b + v i b) = fun i b => tag F g u i b + tag F g v i b := by
  funext i b
  simp [tag,sum_add_distrib,add_div]

lemma tag_sub (u v : X → I → ℝ) :
    tag F g (fun i b => u i b - v i b) = fun i b => tag F g u i b - tag F g v i b := by
  funext i b
  simp [tag,sum_sub_distrib,sub_div]

lemma tag_scale (c : ℝ) (u : X → I → ℝ) :
    tag F g (fun i b => c * u i b) = fun i b => c * tag F g u i b := by
  funext i b
  simp [tag,← mul_sum,mul_div_assoc]

lemma tag_const (c : ℝ) : tag F g (fun _ _ => c) = fun _ _ => c := by
  have hr : r ≠ 0 := by positivity
  funext i b
  simp [tag,hr]

lemma dot_add (u v w : X → I → ℝ) :
    dot u (fun i b => v i b + w i b) = dot u v + dot u w := by
  simp [dot,mul_add,sum_add_distrib,add_div]

lemma dot_sub (u v w : X → I → ℝ) :
    dot u (fun i b => v i b - w i b) = dot u v - dot u w := by
  simp [dot,mul_sub,sum_sub_distrib,sub_div]

lemma dot_scale (u : X → I → ℝ) (c : ℝ) (v : X → I → ℝ) :
    dot u (fun i b => c * v i b) = c * dot u v := by
  simp only [dot,mul_left_comm _ c,← mul_sum,mul_div_assoc]

lemma dot_point (u : X → I → ℝ) (i : X) (b : I) :
    dot u (point i b) = u i b / (r * Fintype.card I) := by
  simp only [dot,point,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,← ite_sum_zero]

local notation "B" => ZMod 2

variable (e : X) (d : B ≃+ Dual B B) (hb : d 1 1 = 1) (he : traceDual hX hn e e = 1)
local notation "P" => phi hX d e 1

include hb he in
lemma dot_const (k : Mode) (c : ℝ) : dot (P k) (fun _ _ => c) = 0 := by
  have sig := signs hX e d hb
  cases k <;> simp only [dot,sum_bit,(sig _ _).1,(sig _ _).2.1,(sig _ _).2.2,
    sum_add_distrib,← sum_mul,zero_sign hX hn e he] <;> norm_num [chi]

variable (g : X → B) (m w : X → B → ℝ) (u x y s R V d₀ d₁ : ℝ)

local notation "K" => tag F g
local notation "J" => tag F.symm (g ∘ F.symm)

/-- The tag part after replacing the missing value at the zero word. -/
def nextTag (F : Equiv.Perm X) (g : X → B) (m : X → B → ℝ) (s V : ℝ) (i : X) (b : B) :=
  r * tag F g m i b - s * V * point 0 1 i b

/-- The exchange formula after clearing the denominator. -/
def Decomp (m w : X → B → ℝ) (u x y s R d₀ d₁ : ℝ) : Prop :=
  ∀ i b, r * m i b = r * Z hX e d u x y s R i b +
    (w i b - (r*d₀) * point 0 0 i b - (r*d₁) * point e 1 i b)

variable (hm : Decomp hX e d m w u x y s R d₀ d₁)

include hm in
theorem expand :
    nextTag F g m s V = fun i b =>
      r * (u * K (P bit) i b + x * K (P both) i b + y * K (P word) i b +
        s * R * (K (point e 1) i b - 1/(2*r))) +
      (K w i b - (r*d₀) * point 0 0 i b - (r*d₁) * K (point e 1) i b) -
      s * V * point 0 1 i b := by
  have eq := congrArg (tag F g) (funext fun i => funext fun b => hm i b)
  unfold Z at eq
  simp only [tag_add,tag_sub,tag_scale,tag_const,fixed] at eq
  funext i b
  exact congrArg (· - s*V*point 0 1 i b) (congrFun (congrFun eq i) b)

include hm hb he in
theorem projection (k : Mode) :
    dot (P k) (nextTag F g m s V) =
      u * (r * dot (P k) (K (P bit))) + x * (r * dot (P k) (K (P both))) +
      y * (r * dot (P k) (K (P word))) + R/2 * (s * J (P k) e 1) -
      d₀/2 + dot (P k) (K w) - d₁/2 * J (P k) e 1 -
      s * V * P k 0 1 / (2*r) := by
  have hr : r ≠ 0 := by positivity
  have h₀ : P k 0 0 = 1 := by simp [phi,sign,Even.psi,chi]
  have col : dot (P k) (K (point e 1)) = J (P k) e 1 / (r*2) := by
    rw [transpose,dot_point,ZMod.card,Nat.cast_ofNat]
  rw [expand hX F e d g m w u x y s R V d₀ d₁ hm]
  simp only [dot_add,dot_sub,dot_scale,dot_const hX hn e d hb he,col,
    dot_point,ZMod.card,Nat.cast_ofNat,h₀]
  field_simp
  ring

include hm hb he in
theorem entries (hs : 0 < s) (hsq : s^2 = r) (hw : w 0 1 = 0)
    (ret : K (point e 1) e 1 = 0) :
    let h := nextTag F g m s V
    h 0 0 / r = u+x+y-d₀ + w 0 0/r - R/(2*s) ∧
    h 0 1 / r = y-u-x - R/(2*s) - V/s ∧
    h e 1 / s = u*(s*K (P bit) e 1) + x*(s*K (P both) e 1) +
      y*(s*K (P word) e 1) - R/2 + K w e 1 / s := by
  have ne : e ≠ 0 := by intro h; simp [h] at he
  have sig := signs hX e d hb
  rw [expand hX F e d g m w u x y s R V d₀ d₁ hm]
  simp only [tag_zero,ret,hw,(sig _ _).1,(sig _ _).2.1,(sig _ _).2.2]
  norm_num [point,ne,Ne.symm ne,Even.psi,chi,← hsq]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring


include hm in
theorem split_step (i : X) (hi : i ≠ 0) (b : B) :
    nextTag F g m s V i b = r * K (Z hX e d u x y s R) i b +
      K (fun j c => w j c - (r*d₁)*point e 1 j c) i b := by
  rw [expand hX F e d g m w u x y s R V d₀ d₁ hm]
  unfold Z
  simp only [tag_add,tag_sub,tag_scale,tag_const,show ∀ c, point (0:X) (1:B) i c = 0 by
    simp [point,hi],show point (0:X) (0:B) i b = 0 by simp [point,hi],mul_zero,sub_zero]

include he hb in
/-- The exchanged state supplies the decomposition and the next corner. -/
theorem odd_step (S : State X B) (A : X ≃+ X) (c : X) (L : (X × X × B) ≃+ (X × X × B))
    {a : X} (hne : a ≠ 0) (ha : traceDual hX hn e a = 0)
    (hL : ∀ j z b, L (j,z,b) = (j + traceDual hX hn e (j+z) • e,
      z + (traceDual hX hn e (j+z) + b) • e,b))
    (valid : S.Valid) (h₀ : S.corner 0 = 0) (h₁ : S.corner 1 = r*s*R)
    (center : ∑ b, ∑ i, ∑ w, S.read a (w,i,b) = 0) (hs : 0 < s) :
    let M := mean L (S.read a)
    let W := fun j b => lists (traceDual hX hn e) e b b (S.p + S.q) j
    let T := update F g A c L (S.read a) a
    let v := S.h e 1 / s
    Decomp hX e d M W (dot (P bit) S.h) (dot (P word) S.h) (dot (P both) S.h)
      s R (S.h 0 0/r) (S.h 0 1/r) ∧ W 0 1 = 0 ∧ T.h = nextTag F g M s v ∧
      T.corner 1 = r*s*v := by
  have hr : r ≠ 0 := by positivity
  have hc := corner hX hn e ha he S L (by simp [hL])
  have hz : S.read a (L (0,0,0)) = 0 := by
    simp [hL,State.read,h₀,(valid 0).1,Ne.symm hne]
  dsimp only
  refine ⟨?_,by simp [lists],?_,?_⟩
  · intro j b
    rw [odd_exchange hX hn e ha he d hb S L hL valid h₀ h₁ center, mul_add,
      mul_div_cancel₀ _ hr,mul_div_cancel₀ _ hr,mul_div_cancel₀ _ hr]
  · funext i b
    rcases bit_cases b with rfl|rfl <;> simp [update,nextTag,point,hz,hc,mul_div_cancel₀ _ hs.ne']
  · simp only [update,hc]
    field_simp

end KeyAlternating.Difference
