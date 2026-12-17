import KeyAlternating.DifferenceExchange
import KeyAlternating.TagTests

/-!
# Coordinates of the exchange average

Centering fixes the constant coefficient. In odd dimension the corner
also determines a point mass on the selected trace half.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Difference

open Fast Mode

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I]

local notation "r" => (Fintype.card X : ℝ)

lemma total (S : State X I) (valid : S.Valid) (a : X) (b : I) :
    (∑ i, ∑ w, S.read a (w,i,b)) = r * (∑ i, S.h i b) + S.corner b := by
  obtain ⟨_,hp,hq⟩ := valid b
  simp only [State.read,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul,hp,hq,← mul_sum]
  ring

variable {n : ℕ} (hX : Fintype.card X = 2^n) (hn : n ≠ 0) (e : X)
local notation "ℓ" => traceDual hX hn e

lemma trace_sign (i : X) : chi (ℓ i) = Even.psi hX (e*i) := by
  simp [traceDual_apply, Even.psi, Gold.trForm]

lemma zero_sign (he : ℓ e = 1) :
    ∑ i, (Even.psi hX (e*i) : ℝ) = 0 := by
  have nz : ℓ ≠ 0 := by intro h; simp [h] at he
  simp_rw [← trace_sign hX hn]
  exact_mod_cast (show ∑ i, chi (ℓ i) = 0 by simp [sum_chi,nz])

variable {a : X} (ha : traceDual hX hn e a = 0) (he : traceDual hX hn e e = 1)

section Even

variable (S : State X Unit) (L : (X × X × Unit) ≃+ (X × X × Unit))

include ha he in
theorem even_exchange (hL : ∀ j z, L (j,z,0) = (j + ℓ (j+z) • e,z + ℓ (j+z) • e,0))
    (valid : S.Valid) (h₀ : S.corner 0 = 0)
    (center : ∑ i, ∑ w, S.read a (w,i,0) = 0) (j : X) :
    mean L (S.read a) j 0 =
      (Even.psi hX (e*j) : ℝ) * contrast ℓ 0 S.h +
        (lists ℓ e 0 0 (S.p + S.q) j - if j = 0 then S.h 0 0 else 0) / r := by
  have hr : r ≠ 0 := by positivity
  rw [total S valid,h₀,add_zero,mul_eq_zero] at center
  rw [exchange ℓ e he L 0 0 (by simpa using hL) S ha,trace_sign hX hn]
  simp [avg,center.resolve_left hr,h₀,show chi 0 = 1 from rfl]
  split <;> ring

end Even

local notation "B" => ZMod 2

lemma sum_bit (f : B → ℝ) : ∑ b, f b = f 0 + f 1 := by
  have h : (univ : Finset B) = {0,1} := by
    ext b
    rcases bit_cases b with rfl|rfl <;> simp
  rw [h,sum_pair zero_ne_one]

variable (d : B ≃+ Dual B B) (hb : d 1 1 = 1) (S : State X B)
  (L : (X × X × B) ≃+ (X × X × B)) {s R : ℝ}

local notation "P" => phi hX d e 1

include hb in
lemma signs (i : X) (b : B) :
    P bit i b = (chi b : ℝ) ∧ P word i b = (Even.psi hX (e*i) : ℝ) ∧
    P both i b = (chi b : ℝ) * Even.psi hX (e*i) := by
  have eq : d 1 b = b := by rcases bit_cases b with rfl|rfl; exact map_zero _; exact hb
  simp [phi,sign,mask,freq,eq,show Even.psi hX 0 = 1 by simp [Even.psi,chi],
    show chi 0 = 1 from rfl]

def Z (u x y s R : ℝ) (i : X) (b : B) :=
  u * P bit i b + x * P both i b + y * P word i b +
    s * R * (point e 1 i b - 1/(2*r))

include hb in
lemma coordinates (h : X → B → ℝ) (j : X) (b : B) :
    avg b h + (chi (ℓ j) : ℝ) * chi b * contrast ℓ b h =
      ((avg 0 h + avg 1 h)/2 + dot (P bit) h * P bit j b +
        dot (P word) h * P both j b + dot (P both) h * P word j b) := by
  have sig := signs hX e d hb
  simp only [dot,sum_bit,(sig _ _).1,(sig _ _).2.1,(sig _ _).2.2,trace_sign hX hn,
    ZMod.card,Nat.cast_ofNat,avg,contrast,sum_add_distrib]
  simp only [← mul_sum]
  rcases bit_cases b with rfl|rfl <;> norm_num [chi] <;> ring

include hb ha he in
/-- The point at the origin and the point at the trace-one word have different coefficients. -/
theorem odd_exchange (hL : ∀ j z b, L (j,z,b) =
      (j + ℓ (j+z) • e,z + (ℓ (j+z) + b) • e,b))
    (valid : S.Valid) (h₀ : S.corner 0 = 0) (h₁ : S.corner 1 = r*s*R)
    (center : ∑ b, ∑ i, ∑ w, S.read a (w,i,b) = 0) (j : X) (b : B) :
    mean L (S.read a) j b =
      Z hX e d (dot (P bit) S.h) (dot (P word) S.h) (dot (P both) S.h) s R j b +
      (lists ℓ e b b (S.p + S.q) j - S.h 0 0 * point 0 0 j b - S.h 0 1 * point e 1 j b) / r := by
  have hr : r ≠ 0 := by positivity
  rw [sum_bit,total S valid,total S valid,h₀,h₁] at center
  have av : (avg 0 S.h + avg 1 S.h)/2 = -(s*R/(2*r)) := by
    unfold avg
    field_simp
    apply mul_left_cancel₀ hr
    linarith
  rw [exchange ℓ e he L b b (fun i z => hL i z b) S ha,
    coordinates hX hn e d hb, av]
  rcases bit_cases b with rfl|rfl <;> simp [Z,point,h₀,h₁] <;> split_ifs <;> field_simp <;> ring

include ha he in
theorem corner (hL : L (0,0,1) = (0,e,1)) :
    S.read a (L (0,0,1)) = S.h e 1 := by
  have ne : e ≠ 0 := by intro h; simp [h] at he
  have h : e ≠ a := fun h => by rw [← h] at ha; exact zero_ne_one (ha.symm.trans he)
  simp [hL,State.read,ne,h]

end KeyAlternating.Difference
