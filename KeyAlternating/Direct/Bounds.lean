import KeyAlternating.Direct.Scalar
import KeyAlternating.Direct.Lift

/-!
# Sizes of the two inputs to the tag transition

The total sum and the sum of squares control the mass after removing
the zero tag. The exchange preserves the total sum of the lists.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Direct

open Fast Mode

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]

local notation "r" => (Fintype.card X : ℝ)
local notation "E" => (univ.erase (0 : X))

private lemma erase_bound (hl : Fintype.card I ≤ 2) (f : X → I → ℝ) :
    energyNZ f + mass f ^ 2 ≤ 5 * (∑ i, ∑ b, f i b ^ 2) + 2 * (∑ i, ∑ b, f i b)^2 := by
  have h : (∑ b, f 0 b)^2 ≤ 2 * ∑ b, f 0 b^2 := by
    have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (f 0)
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at a
    exact a.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity))
  unfold energyNZ mass
  rw [← add_sum_erase _ (fun i => ∑ b, f i b ^ 2) (mem_univ 0),
    ← add_sum_erase _ (fun i => ∑ b, f i b) (mem_univ 0)]
  nlinarith [sq_nonneg (2*(∑ b, f 0 b) + ∑ i ∈ E, ∑ b, f i b),
    show 0 ≤ ∑ i ∈ E, ∑ b, f i b^2 by positivity,show 0 ≤ ∑ b, f 0 b^2 by positivity]

/-- The same estimate covers an absent bit by taking the point coefficient to be zero. -/
theorem lists_bound (hl : Fintype.card I ≤ 2) (t : Dual (ZMod 2) X) (e : X) (he : t e = 1)
    (B : I → ZMod 2) (k : I) (S : State X I) (valid : S.Valid) (a : ℝ)
    (hp : ∑ i, ∑ b, S.p i b ^ 2 ≤ 2*r^2) (hq : ∑ i, ∑ b, S.q i b ^ 2 ≤ 2*r^2)
    (hm : |∑ b, S.h 0 b| ≤ 2*r) (ha : |a| ≤ r) :
    let W := fun i b => lists t e b (B b) (S.p + S.q) i - a * point e k i b
    energyNZ W + mass W ^ 2 ≤ r^2 * 14^2 := by
  intro W
  let U := fun i b => lists t e b (B b) (S.p + S.q) i
  have hU : ∑ i, ∑ b, U i b ^ 2 ≤ 16*r^2 := by
    have p : ∑ i, ∑ b, (S.p + S.q) i b ^ 2 ≤ 8*r^2 := by
      have h (i : X) (b : I) : (S.p + S.q) i b ^ 2 ≤ 2*S.p i b ^ 2 + 2*S.q i b ^ 2 := by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (S.p i b - S.q i b)]
      refine (sum_le_sum fun i _ => sum_le_sum fun b _ => h i b).trans ?_
      simp only [sum_add_distrib,← mul_sum]
      linarith
    rw [sum_comm]
    refine (sum_le_sum fun b _ => list_energy t e he b (B b) (S.p + S.q)).trans ?_
    rw [← mul_sum,sum_comm]
    linarith
  have su : ∑ i, ∑ b, U i b = ∑ b, S.h 0 b := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [show ∑ i, U i b = ∑ j, (S.p + S.q) j b from list_sum t e he b _ _]
    simp [(valid b).2.1,(valid b).2.2,sum_add_distrib]
  have tot : ∑ i, ∑ b, W i b = (∑ b, S.h 0 b) - a := by
    rw [← su]
    simp [W,U,point,sum_sub_distrib]
  have sq : ∑ i, ∑ b, W i b^2 ≤ 34*r^2 := by
    have pt (i : X) (b : I) : W i b^2 ≤ 2*U i b^2 + 2*(a*point e k i b)^2 := by
      change (U i b - _)^2 ≤ _
      nlinarith [sq_nonneg (U i b + a*point e k i b)]
    refine (sum_le_sum fun i _ => sum_le_sum fun b _ => pt i b).trans ?_
    have one : ∑ i, ∑ b, (a*point e k i b)^2 = a^2 := by
      simp [point,mul_ite,ite_pow]
    simp only [sum_add_distrib,← mul_sum,one]
    have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at ha'
    linarith
  have m : |∑ i, ∑ b, W i b| ≤ 3*r := by
    rw [tot]
    exact (abs_sub _ _).trans (by linarith)
  have m' := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs] at m'
  exact (erase_bound hl W).trans (by nlinarith [sq_nonneg r])

local notation "B" => ZMod 2

variable {n : ℕ} (hX : Fintype.card X = 2^n) (hn : n ≠ 0)
  (e : X) (he : traceDual hX hn e e = 1) (d : B ≃+ Dual B B) (hb : d 1 1 = 1)

include he hb in
theorem odd_bound (u x y s R : ℝ) (hsq : s^2 = r) :
    let z := Z hX e d u x y s R
    energyNZ z + mass z ^ 2 ≤ r * (10 * (|u|+|x|+|y|+|R|))^2 := by
  intro z
  have sig := signs hX e d hb
  have hr : r ≠ 0 := by positivity
  have tot : ∑ i, ∑ b, z i b = 0 := by
    simp only [z,Z,sum_add_distrib,sum_sub_distrib,← mul_sum,point,← ite_sum_zero,
      sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,ZMod.card,
      Nat.cast_ofNat]
    simp only [sum_bit,(sig _ _).1,(sig _ _).2.1,(sig _ _).2.2,sum_add_distrib,← mul_sum,
      zero_sign hX hn e he]
    norm_num [chi]
  have pt (i : X) (b : B) : z i b ^ 2 ≤
      5*(u^2 + x^2 + y^2 + (s*R*point e 1 i b)^2 + (s*R/(2*r))^2) := by
    have eq (k : Mode) : phi hX d e 1 k i b ^ 2 = 1 := by
      unfold phi sign Even.psi chi
      split_ifs <;> norm_num
    have aux (a b c d e : ℝ) : (a+b+c+(d-e))^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
      nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a+e),
        sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b+e),sq_nonneg (c-d),sq_nonneg (c+e),
        sq_nonneg (d+e)]
    simp only [z,Z,mul_sub,mul_one_div]
    refine (aux _ _ _ _ _).trans ?_
    simp only [mul_pow,eq,mul_one,le_refl]
  have sq : ∑ i, ∑ b, z i b ^ 2 ≤ 20*r*(|u|+|x|+|y|+|R|)^2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun b _ => pt i b).trans ?_
    have one : ∑ i, ∑ b, (s*R*point e (1:B) i b)^2 = (s*R)^2 := by
      simp [point,mul_ite,ite_pow]
    simp only [sum_add_distrib,← mul_sum,one,sum_const,card_univ,nsmul_eq_mul,ZMod.card,
      Nat.cast_ofNat]
    have h1 : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := X)
    have h2 : (s*R/(2*r))^2 ≤ R^2 := by
      rw [div_pow,mul_pow,hsq,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show r ≤ (2*r)^2 by nlinarith) (sq_nonneg R)]
    have h3 : u^2+x^2+y^2+R^2 ≤ (|u|+|x|+|y|+|R|)^2 := by
      rw [← sq_abs u,← sq_abs x,← sq_abs y,← sq_abs R]
      nlinarith [show 0 ≤ |u| * |x| by positivity,show 0 ≤ (|u|+|x|) * |y| by positivity,
        show 0 ≤ (|u|+|x|+|y|) * |R| by positivity]
    rw [mul_pow s R,hsq]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ r by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ r by positivity),
      show 0 ≤ r*(u^2+x^2+y^2) by positivity]
  refine (erase_bound (by simp) z).trans ?_
  rw [tot]
  linarith


include he in
theorem even_bound (x : ℝ) :
    let z := fun i (_ : Unit) => x * (Even.psi hX (e*i) : ℝ)
    energyNZ z + mass z ^ 2 ≤ r * (3 * |x|)^2 := by
  intro z
  refine (erase_bound (by simp) z).trans ?_
  have sq (i : X) : (Even.psi hX (e*i) : ℝ)^2 = 1 := by
    unfold Even.psi chi
    split <;> norm_num
  simp [z,mul_pow,sq,← mul_sum,zero_sign hX hn e he,sq_abs]
  nlinarith [show 0 ≤ r * x^2 by positivity]


variable (F : Equiv.Perm X) {s L : ℝ}
local notation "t" => traceDual hX hn e

include he hb in
/-- The two squared estimates at odd widths use only the sizes of the original lists and scalars. -/
theorem odd_lift (g : X → B) (S : State X B) (valid : S.Valid)
    (hsq : s^2 = r) (chg : CompactOdd.Changes hX d F g s L)
    (m : X → B → ℝ) (u x y R V : ℝ)
    (hm : Decomp hX e d m (fun i b => lists t e b b (S.p + S.q) i)
      u x y s R (S.h 0 0/r) (S.h 0 1/r))
    (hp : ∑ i, ∑ b, S.p i b ^ 2 ≤ 2*r^2) (hq : ∑ i, ∑ b, S.q i b ^ 2 ≤ 2*r^2)
    (hd : ∀ b, |S.h 0 b| ≤ r) :
    let D := 2*(60 + 32*L^2)
    let z := Z hX e d u x y s R
    let h := nextTag F g m s V
    energyNZ (fun i b => h i b - r * tag F g z i b) / r ≤ D * 14^2 ∧
    energyNZ (fun i b => r * tag F g z i b) / r ≤ D*s^2*(10*(|u|+|x|+|y|+|R|))^2 := by
  have hr : r ≠ 0 := by positivity
  have h0 : |∑ b, S.h 0 b| ≤ 2*r := by
    rw [sum_bit]
    exact (abs_add_le _ _).trans (by linarith [hd 0,hd 1])
  refine lift hX hn d F g hsq chg _ _ _ _ _ (split_step hX F e d g m _ u x y s R V _ _ hm)
    (odd_bound hX hn e he d hb u x y s R hsq) ?_
  exact lists_bound (by simp) t e he id 1 S valid _ hp hq h0
    (by rw [mul_div_cancel₀ _ hr]; exact hd 1)

section Even

variable (d₀ : Unit ≃+ Dual B Unit) (g : X → Unit)

include he in
/-- At even widths the corner vanishes and there is no exceptional point in the second half. -/
theorem even_step (S : State X Unit) (A : X ≃+ X) (c : X)
    (Q : (X × X × Unit) ≃+ (X × X × Unit)) {a : X} (hne : a ≠ 0) (ha : t a = 0)
    (hQ : ∀ j z, Q (j,z,0) = (j + t (j+z) • e,z + t (j+z) • e,0))
    (valid : S.Valid) (h₀ : S.corner 0 = 0) (center : ∑ i, ∑ w, S.read a (w,i,0) = 0) :
    let m := mean Q (S.read a)
    let T := update F g A c Q (S.read a) a
    let x := dot (sign hX d₀ 0 e) S.h
    (∀ i b, r*m i b = r*(x * sign hX d₀ 0 e i b) +
      (lists t e b 0 (S.p + S.q) i - r*(S.h 0 0/r) * point 0 0 i b)) ∧
    T.h = fun i b => r * tag F g m i b := by
  have hr : r ≠ 0 := by positivity
  have sig (i : X) (b : Unit) : sign hX d₀ 0 e i b = (Even.psi hX (e*i) : ℝ) := by
    rw [sign,map_zero d₀,LinearMap.zero_apply]
    simp [chi]
  have eq : dot (sign hX d₀ 0 e) S.h = contrast t 0 S.h := by
    simp [dot,contrast,sig,trace_sign hX hn]
  have hz : S.read a (Q (0,0,0)) = 0 := by
    rw [show Q (0,0,0) = (0,0,0) from map_zero Q]
    simp [State.read,h₀,(valid 0).1,Ne.symm hne]
  refine ⟨?_,?_⟩
  · intro i b
    rw [Subsingleton.elim b 0,even_exchange hX hn e ha he S Q hQ valid h₀ center,
      mul_add,mul_div_cancel₀ _ hr,mul_div_cancel₀ _ hr,eq,sig]
    by_cases hi : i = 0 <;> simp [point,hi,mul_comm]
  · funext i b
    rw [Subsingleton.elim b 0]
    simp only [update,hz,ite_self,sub_zero]

include he in
theorem even_lift (S : State X Unit) (valid : S.Valid)
    (hsq : s^2 = r) (chg : Fast.Changes hX d₀ F g s L)
    (m : X → Unit → ℝ) (x : ℝ)
    (hm : ∀ i b, r*m i b = r*(x * sign hX d₀ 0 e i b) +
      (lists t e b 0 (S.p + S.q) i - r*(S.h 0 0/r) * point 0 0 i b))
    (hp : ∑ i, ∑ b, S.p i b ^ 2 ≤ 2*r^2) (hq : ∑ i, ∑ b, S.q i b ^ 2 ≤ 2*r^2)
    (hd : |S.h 0 0| ≤ r) :
    let D := 2*(60 + 32*L^2)
    let z := fun i (_ : Unit) => x * (Even.psi hX (e*i) : ℝ)
    energyNZ (fun i b => r * tag F g m i b - r * tag F g z i b) / r ≤ D * 14^2 ∧
    energyNZ (fun i b => r * tag F g z i b) / r ≤ D*s^2*(3*|x|)^2 := by
  have sites : CompactOdd.Changes hX d₀ F g s L := by
    obtain ⟨U,a,γ,ha,hγ,hU,same⟩ := chg.sites
    exact ⟨U,a,γ,0,ha,hγ,hU,fun b j hj =>
      ⟨(same b j hj).1,fun hb => (hb (Subsingleton.elim _ _)).elim⟩⟩
  have h0 : |∑ b, S.h 0 b| ≤ 2*r := by
    simpa using (hd.trans (show r ≤ 2*r by linarith [abs_nonneg (S.h 0 0)]))
  refine lift hX hn d₀ F g hsq sites _ _ _ _ _ ?_ (even_bound hX hn e he x)
    (lists_bound (by simp) t e he (fun _ => 0) 0 S valid 0 hp hq h0 (by simp))
  intro i hi b
  have eq := congrArg (tag F g) (funext fun i => funext fun b => hm i b)
  have sig (j : X) (c : Unit) : sign hX d₀ 0 e j c = (Even.psi hX (e*j) : ℝ) := by
    rw [sign,map_zero d₀,LinearMap.zero_apply]
    simp [chi]
  simp only [tag_add,tag_sub,tag_scale,fixed,sig] at eq
  have a := congrFun (congrFun eq i) b
  simp only [tag_scale,zero_mul,sub_zero]
  simpa [point,hi] using a

end Even
end KeyAlternating.Direct
