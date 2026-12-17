import KeyAlternating.Direct.Scalar

/-!
# Cancellation of the leading terms

The even map vanishes after two steps. In odd dimension the fourth
iterate has one-dimensional image and the fifth vanishes.
-/

open Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Direct

open Fast Mode

def evenLead (v : ℝ × ℝ) := (v.2-v.1,v.2-v.1)

theorem even_square (v : ℝ × ℝ) : evenLead^[2] v = 0 := by
  simp [Function.iterate_succ_apply,evenLead]

abbrev Vector6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def oddLead (v : Vector6) : Vector6 :=
  let (a,u,x,y,V,R) := v
  let z := u+x
  (z+y-a,z-a/2-R/4,y-a/2+R/2,z-a/2+R/4,y-z-R/2,V)

theorem fourth (a u x y V R : ℝ) :
    oddLead^[4] (a,u,x,y,V,R) =
      let t := (-a+2*y+V)/8
      (2*t,3*t,-2*t,t,0,0) := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,oddLead,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem fifth (v : Vector6) : oddLead^[5] v = 0 := by
  obtain ⟨a,u,x,y,V,R⟩ := v
  rw [Function.iterate_succ_apply',fourth]
  change _ = ((0:ℝ),0,0,0,0,0)
  simp only [oddLead,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by trivial⟩


private lemma product {a z C : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ C) : |a*z| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hz

private lemma error_sum {u x y R V D s a b c t p q j k v z : ℝ}
    (hs : 1 ≤ s) (hu : |u| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hR : |R| ≤ 1) (hV : |V| ≤ 1) (hz : |z| ≤ 1) (hv : |v| ≤ 1)
    (ha : |a-p| ≤ D*(2+D)/s) (hb : |b-q| ≤ D*(2+D)/s) (hc : |c-j| ≤ D*(2+D)/s)
    (ht : |s*t-k| ≤ D/s) (hk : |k| ≤ 1) :
    |u*a+x*b+y*c+R/2*(s*t)-z/2*t-V*v/(2*s) - (u*p+x*q+y*j+R/2*k)| ≤
      (3*(D*(2+D)) + D + 1)/s := by
  have hp : 0 < s := by linarith
  have hd : 0 ≤ D := by simpa using (le_div_iff₀ hp).mp ((abs_nonneg _).trans ht)
  have bt : |t| ≤ (D+1)/s := by
    rw [le_div_iff₀ hp,mul_comm,← show |s| = s from abs_of_pos hp,← abs_mul]
    have h := div_le_self hd hs
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ht,abs_le.mp hk]
  have bv : |V*v/s| ≤ 1/s := by
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (product hV hv) hp.le
  have h1 := abs_le.mp (product hu ha)
  have h2 := abs_le.mp (product hx hb)
  have h3 := abs_le.mp (product hy hc)
  have h4 := abs_le.mp (product hR ht)
  have h5 := abs_le.mp (product hz bt)
  rw [abs_le]
  ring_nf at h1 h2 h3 h4 h5 bv ⊢
  constructor <;> linarith only [h1,h2,h3,h4,h5,abs_le.mp bv]

local notation "B" => ZMod 2

variable {X : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module B X] {n : ℕ} (hX : Fintype.card X = 2^n) (hn : n ≠ 0)
  (F : Equiv.Perm X) (e : X) (d : B ≃+ Dual B B) (hb : d 1 1 = 1)
  (he : traceDual hX hn e e = 1) (g : X → B)
  (m w : X → B → ℝ) {u x y s R V d₀ d₁ D : ℝ}

local notation "r" => (Fintype.card X : ℝ)
local notation "P" => phi hX d e 1
local notation "K" => tag F g

include hb he in
/-- The three projections have a common error bound. -/
theorem odd_projection (hm : Decomp hX e d m w u x y s R d₀ d₁)
    (H : CompactOdd.Targets hX d F g e 1 s D) (hs : 1 ≤ s) (hsq : s^2 = r)
    (hu : |u| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hR : |R| ≤ 1) (hV : |V| ≤ 1) (hz : |d₁| ≤ 1) (i : Mode) :
    let lead := oddLead (d₀,u,x,y,V,R)
    let a := match i with
      | bit => lead.2.1
      | word => lead.2.2.1
      | both => lead.2.2.2.1
    |dot (P i) (nextTag F g m s V) - (a + dot (P i) (K w))| ≤ (3*(D*(2+D))+D+1)/s := by
  have hp : 0 < s := by linarith
  have hv : |P i 0 1| ≤ 1 := by
    simp only [phi,sign,Even.psi,chi]
    split_ifs <;> norm_num
  have h := tests hX d H hb hs hsq i
  have bound := error_sum hs hu hx hy hR hV hz hv (h bit).1 (h both).1 (h word).1
    (h bit).2.2 (by cases i <;> norm_num [inVal])
  have eq : s*V*P i 0 1/(2*r) = V*P i 0 1/(2*s) := by rw [← hsq]; field_simp
  rw [projection hX hn F e d hb he g m w u x y s R V d₀ d₁ hm,eq]
  refine le_of_eq_of_le (congrArg abs ?_) bound
  cases i <;> simp [oddLead,coeff,inVal] <;> ring

include hb he in
/-- The zero tag and the trace-one tag supply the remaining scalar coordinates. -/
theorem odd_entries (hm : Decomp hX e d m w u x y s R d₀ d₁)
    (H : CompactOdd.Targets hX d F g e 1 s D) (hs : 1 ≤ s) (hsq : s^2 = r)
    (hw : w 0 1 = 0) (hu : |u| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hR : |R| ≤ 1) (hV : |V| ≤ 1) :
    let h := nextTag F g m s V
    let lead := oddLead (d₀,u,x,y,V,R)
    |h 0 0/r - (lead.1 + w 0 0/r)| ≤ 1/(2*s) ∧
    |h 0 1/r - (y-u-x)| ≤ 3/(2*s) ∧
    |h e 1/s - (lead.2.2.2.2.1 + K w e 1 / s)| ≤ 3*D/s := by
  have hp : 0 < s := by linarith
  have h := entries hX hn F e d hb he g m w u x y s R V d₀ d₁ hm hp hsq hw (no_return hX d H)
  have t := tests hX d H hb hs hsq
  have a := abs_le.mp (product hu (t bit bit).2.1)
  have b := abs_le.mp (product hx (t both bit).2.1)
  have c := abs_le.mp (product hy (t word bit).2.1)
  norm_num [outVal] at a b c
  have h1 : |R/(2*s)| ≤ 1/(2*s) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*s)]
    exact div_le_div_of_nonneg_right hR (by positivity)
  have h2 : |V/s| ≤ 1/s := by
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right hV hp.le
  simp only [oddLead,h.1,h.2.1,h.2.2,abs_le]
  ring_nf at a b c h1 h2 ⊢
  refine ⟨?_,?_,?_⟩
  · constructor <;> linarith only [abs_le.mp h1]
  · constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2]
  · constructor <;> linarith only [a,b,c]


/-- At even widths a single sign and the value at zero suffice. -/
theorem even_update (d : Unit ≃+ Dual B Unit) (g : X → Unit)
    (m w : X → Unit → ℝ) (hs : 1 ≤ s) (hsq : s^2 = r)
    (h : |tagAmplitude hX d F g 0 e e - s| ≤ D) (hx : |x| ≤ 1)
    (hm : ∀ i b, r * m i b = r * (x * sign hX d 0 e i b) +
      (w i b - r*d₀ * point 0 0 i b)) :
    let lead := evenLead (d₀,x)
    let h' := fun i b => r * tag F g m i b
    h' 0 0 / r = lead.1 + w 0 0 / r ∧
    |dot (sign hX d 0 e) h' - (lead.2 + dot (sign hX d 0 e) (tag F g w))| ≤ D*(2+D)/s := by
  have hr : r ≠ 0 := by positivity
  have eq := congrArg (tag F g) (funext fun i => funext fun b => hm i b)
  simp only [tag_add,tag_sub,tag_scale,fixed] at eq
  have h₀ : sign hX d 0 e 0 0 = 1 := by
    rw [sign,map_zero (d 0),mul_zero]
    simp [Even.psi,chi]
  dsimp only [evenLead]
  rw [eq]
  constructor
  · rw [tag_zero,hm,h₀]
    simp [point]
    field_simp
    ring
  · simp only [dot_add,dot_sub,dot_scale,dot_point,h₀,Fintype.card_unit,Nat.cast_one,mul_one]
    refine le_of_eq_of_le (congrArg abs ?_) (product hx (even_test hX d hs hsq h))
    field_simp
    ring

end KeyAlternating.Direct
