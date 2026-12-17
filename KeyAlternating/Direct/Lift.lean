import KeyAlternating.Direct.Exchange
import KeyAlternating.Compact.OddTransferNorm

/-!
# Bounds away from the zero tag

Subtract the constant part of the unsigned counts. The signed counts
need no correction. Summing the channel bounds gives a bound for the
tag transition on arbitrary functions.
-/

open Finset Module
set_option linter.unusedSectionVars false
noncomputable section

namespace KeyAlternating.Direct

open Fast

variable {X I : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2]
  [Module (ZMod 2) X] [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
  {n : ℕ} (hX : Fintype.card X = 2^n) (hn : n ≠ 0) (d : I ≃+ Dual (ZMod 2) I)
  (F : Equiv.Perm X) (g : X → I) {s L : ℝ}

local notation "r" => (Fintype.card X : ℝ)
local notation "l" => (Fintype.card I : ℝ)
local notation "E" => (univ.erase (0 : X))

def mass (f : X → I → ℝ) := ∑ i ∈ E, ∑ b, f i b

def energyNZ (f : X → I → ℝ) := ∑ i ∈ E, ∑ b, f i b ^ 2

private lemma dual_bound (M : X → X → ℝ) (C : ℝ)
    (h : ∀ w : X → ℝ, ∑ j ∈ E, (∑ i ∈ E, w i * M i j)^2 ≤ C * ∑ i ∈ E, w i^2)
    (u : X → ℝ) :
    ∑ i ∈ E, (∑ j ∈ E, M i j * u j)^2 ≤ C * ∑ j ∈ E, u j^2 := by
  let w := fun i => ∑ j ∈ E, M i j * u j
  have eq : ∑ j ∈ E, (∑ i ∈ E, w i * M i j) * u j = ∑ i ∈ E, w i ^ 2 := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, sq, w]
  have t := (sum_mul_sq_le_sq_mul_sq E (fun j => ∑ i ∈ E, w i * M i j) u).trans
    (mul_le_mul_of_nonneg_right (h w) (by positivity))
  rw [eq,sq,mul_comm C,mul_assoc] at t
  rcases (show 0 ≤ ∑ i ∈ E, w i ^ 2 by positivity).eq_or_lt with he|he
  · have := h u
    exact he.symm.le.trans (le_trans (by positivity) this)
  exact le_of_mul_le_mul_left t he

private lemma channel (f : X → I → ℝ) (p : I) (i : X) (hi : i ≠ 0) :
    transform d.toEquiv (fun b => r * tag F g f i b - mass f / l) p =
    ∑ j ∈ E, (signedCount F (channelSign d g p) i j - if p = 0 then 1 else 0) *
      transform d.toEquiv (f j) p := by
  have hr : r ≠ 0 := by positivity
  have hl : l ≠ 0 := by positivity
  have const : ∑ b, (mass f / l) * (chi (d p b) : ℝ) = if p = 0 then mass f else 0 := by
    have h := bit_sum d p 0
    simp only [map_zero,LinearMap.zero_apply,add_zero] at h
    rw [← mul_sum,h]
    split <;> simp [hl]
  have shift (v : X) : ∑ b, f (F (v+i) - F v) (b + (g (v+i) - g v)) *
      (chi (d p b) : ℝ) = channelSign d g p v * channelSign d g p (v+i) *
        transform d.toEquiv (f (F (v+i) - F v)) p := by
    let t := g (v+i) - g v
    rw [← Equiv.sum_comp (Equiv.addRight t)]
    unfold transform
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [show Equiv.addRight t b = b+t from rfl,add_assoc,show t + (g (v+i) - g v) = 0 from two_add_self _,add_zero]
    simp only [channelSign,t,two_sub_eq_add,map_add,chi_add,Int.cast_mul,show d.toEquiv p = d p from rfl]
    ring
  have sumT : (∑ j ∈ E, (if p = 0 then (1:ℝ) else 0) *
      transform d.toEquiv (f j) p) = if p = 0 then mass f else 0 := by
    by_cases hp : p = 0 <;> simp [hp,transform,chi,mass]
  simp only [sub_mul,sum_sub_distrib,sumT]
  unfold transform
  simp only [tag,mul_div_cancel₀ _ hr,sub_mul,sum_sub_distrib,sum_mul]
  congr 1
  rw [sum_comm]
  simp only [signedCount,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := E)]
  refine sum_congr rfl fun v _ => ?_
  have ne : F (v+i) - F v ≠ 0 := sub_ne_zero.mpr (F.injective.ne (by simp [hi]))
  simp [ne]
  exact shift v

include hX hn d in
/-- The squared norm of the scaled transition splits into a centered bound and a mass term. -/
theorem tag_bound (hsq : s^2 = r) (chg : CompactOdd.Changes hX d F g s L)
    (f : X → I → ℝ) :
    energyNZ (fun i b => r * tag F g f i b) ≤
      2 * ((60 + 32*L^2) * r * energyNZ f) + 2 * r * (mass f)^2 := by
  let u := fun i b => r * tag F g f i b - mass f / l
  let C := (60 + 32*L^2) * r
  have per (p : I) : ∑ i ∈ E, transform d.toEquiv (u i) p ^ 2 ≤
      C * ∑ j ∈ E, transform d.toEquiv (f j) p ^ 2 := by
    obtain ⟨S,a,γ,t,ha,hγ,hS,same⟩ := chg.sites
    have coeff : 2*(30*r) + 32*(#S:ℝ)^2 ≤ C := by
      have h := pow_le_pow_left₀ (by positivity) hS 2
      rw [mul_pow,hsq] at h
      unfold C
      linarith
    refine le_trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg (· ^ 2) (channel d F g f p i (ne_of_mem_erase hi)))) ?_
    exact dual_bound _ C (fun w => (CompactOdd.channel_energy hX hn d F g p S ha hγ
      (same p) w).trans (mul_le_mul_of_nonneg_right coeff (by positivity))) _
  have hl : 1 ≤ l := by exact_mod_cast Fintype.card_pos (α := I)
  have hh : energyNZ u ≤ C * energyNZ f := by
    have h := sum_le_sum (s := univ) fun p _ => per p
    rw [sum_comm,← mul_sum,sum_comm (s := (univ : Finset I))] at h
    simp only [energy,← mul_sum] at h
    rw [mul_left_comm C] at h
    exact le_of_mul_le_mul_left h (by linarith : 0 < l)
  have pt (i : X) (b : I) : (r * tag F g f i b)^2 ≤ 2*(u i b)^2 + 2*(mass f / l)^2 := by
    unfold u
    nlinarith [sq_nonneg (r * tag F g f i b - 2 * (mass f / l))]
  refine (sum_le_sum fun i _ => sum_le_sum fun b _ => pt i b).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  refine add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) ?_
  have hcard : (#E:ℝ) ≤ r := by exact_mod_cast card_le_univ _
  have hp : 0 < l := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hcard.trans (le_mul_of_one_le_right
    (by positivity) hl)) (sq_nonneg (mass f))]


/-- The exchange uses each word once for each bit. -/
theorem list_sum (t : Dual (ZMod 2) X) (e : X) (he : t e = 1) (b : I)
    (B : ZMod 2) (p : X → I → ℝ) :
    ∑ j, lists t e b B p j = ∑ j, p j b := by
  let u (j : X) := if t j = B then p (j+e) b else 0
  have eq : ∑ j, u j = ∑ j, u (j+e) := (Equiv.sum_comp (Equiv.addRight e) u).symm
  simp only [lists, ite_add_zero, sum_add_distrib]
  rw [eq,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [u,map_add,he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  generalize t j = c
  rcases bit_cases c with rfl|rfl <;> rcases bit_cases B with rfl|rfl <;>
    simp [CharTwo.add_self_eq_zero]

theorem list_energy (t : Dual (ZMod 2) X) (e : X) (he : t e = 1) (b : I)
    (B : ZMod 2) (p : X → I → ℝ) :
    ∑ j, lists t e b B p j ^ 2 ≤ 2 * ∑ j, p j b ^ 2 := by
  rw [← list_sum t e he b B (fun j c => p j c ^ 2),mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold lists
  split <;> nlinarith [sq_nonneg (p j b - p (j+e) b)]

include hX hn d in
/-- Both lift bounds in squared form. The input bounds use sums over the nonzero tags. -/
theorem lift (hsq : s^2 = r) (chg : CompactOdd.Changes hX d F g s L)
    (Z W h' : X → I → ℝ) (C V : ℝ)
    (step : ∀ i, i ≠ 0 → ∀ b, h' i b = r * tag F g Z i b + tag F g W i b)
    (hZ : energyNZ Z + mass Z ^ 2 ≤ r * V^2)
    (hW : energyNZ W + mass W ^ 2 ≤ r^2 * C^2) :
    let D := 2*(60 + 32*L^2)
    energyNZ (fun i b => h' i b - r * tag F g Z i b) / r ≤ D * C^2 ∧
    energyNZ (fun i b => r * tag F g Z i b) / r ≤ D * s^2 * V^2 := by
  have hr : 0 < r := by positivity
  intro D
  have bound (f : X → I → ℝ) : energyNZ (fun i b => r * tag F g f i b) ≤
      D*r*(energyNZ f + mass f ^ 2) := by
    refine (tag_bound hX hn d F g hsq chg f).trans ?_
    unfold D
    nlinarith [show 0 ≤ r*mass f^2 by positivity,
      show 0 ≤ L^2*r*mass f^2 by positivity]
  have hd : 0 ≤ D*r := by unfold D; positivity
  constructor
  · have eq : r^2 * energyNZ (fun i b => h' i b - r * tag F g Z i b) =
        energyNZ (fun i b => r * tag F g W i b) := by
      simp only [energyNZ,mul_sum,mul_pow]
      refine sum_congr rfl fun i hi => sum_congr rfl fun b _ => ?_
      rw [step i (ne_of_mem_erase hi),add_sub_cancel_left]
    apply (div_le_iff₀ hr).mpr
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    rw [eq]
    exact (bound W).trans ((mul_le_mul_of_nonneg_left hW hd).trans_eq (by ring))
  · rw [hsq,div_le_iff₀ hr]
    exact (bound Z).trans ((mul_le_mul_of_nonneg_left hZ hd).trans_eq (by ring))

end KeyAlternating.Direct
