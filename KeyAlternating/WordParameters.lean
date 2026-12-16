import KeyAlternating.WordIndex
import KeyAlternating.WordExponent
import KeyAlternating.SingletonFiber
import KeyAlternating.ReturnMoments

/-!
# Parameters of the homogeneous permutation at every large word size

The same degree d works over every field of order 2ᵐ. Both powers d and
d − 1 permute the field. The singleton fiber determines the constant c,
before the choice of the nonzero first-word multiplier.
-/

open Finset Filter

namespace KeyAlternating.Homogeneous

/-- Use the first index for which both coprimality tests hold. -/
noncomputable def degree (m : ℕ) := wordExponent (wordIndex m)

/-- Subpolynomial growth in the field size, with the additive two included. -/
theorem degree_small (a : ℕ) : ∀ᶠ m : ℕ in atTop, (degree m + 2)^a ≤ 2^m := by
  filter_upwards [wordIndex_small (12*a)] with m h
  obtain ⟨⟨hv,_,_⟩,bound⟩ := h
  have le : degree m + 2 ≤ 2^(12 * wordIndex m) := by
    have eq := wordExponent_mul hv
    have pos : 2^2 ≤ (2:ℕ)^(12 * wordIndex m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold degree
    rw [show 12 * wordIndex m = 12 * wordIndex m - 1 + 1 by omega, pow_succ]
    omega
  refine (Nat.pow_le_pow_left le a).trans ?_
  rw [← pow_mul, mul_right_comm]
  exact Nat.pow_le_pow_right (by decide) bound

/-- Both exponents are coprime to the order of the multiplicative group. -/
theorem degree_spec :
    ∀ᶠ m : ℕ in atTop, Nat.Coprime (degree m) (2^m-1) ∧
      Nat.Coprime (degree m-1) (2^m-1) ∧ Odd (degree m) ∧
      1 < degree m ∧ degree m < 2^m-1 := by
  filter_upwards [wordIndex_small 12] with m h
  obtain ⟨⟨hv,hL,hT⟩,bound⟩ := h
  obtain ⟨f,g,odd,lo,hi⟩ := wordExponent_spec hv hL hT
  exact ⟨f,g,odd,lo,hi bound⟩

variable {K : Type*} [Field K] [Fintype K]

/-- Extend the power permutation of the units by fixing zero. -/
lemma power_bijective {d : ℕ} (hd : 0 < d) (h : Nat.Coprime d (Fintype.card K-1)) :
    Function.Bijective (fun x : K => x^d) := by
  have hc : (Nat.card Kˣ).Coprime d := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    exact h.symm
  apply Function.Injective.bijective_of_finite
  intro x y e
  change x^d = y^d at e
  by_cases hx : x = 0
  · subst x
    rw [zero_pow hd.ne'] at e
    exact (eq_zero_of_pow_eq_zero e.symm).symm
  have hy : y ≠ 0 := by
    rintro rfl
    exact pow_ne_zero d hx (e.trans (zero_pow hd.ne'))
  have same : (Units.mk0 x hx)^d = (Units.mk0 y hy)^d := Units.ext e
  exact congrArg Units.val (hc.pow_left_bijective.injective same)

/-- The constant gives a unique zero and the two return moment estimates.
The estimate is uniform in the choice of field at each word size. -/
theorem word_parameters :
    ∀ᶠ m : ℕ in atTop, ∀ K : Type*, ∀ [Field K] [Fintype K] [DecidableEq K] [CharP K 2],
      Fintype.card K = 2^m →
      ∃ (f g : Equiv.Perm K) (c : K), (∀ x, f x = x ^ degree m) ∧
        (∀ x, g x = x ^ (degree m - 1)) ∧ c ≠ 0 ∧ (∃! x, x + f x + c = 0) ∧
        let H := fiberExcess (fun x => x + f x + c)
        H 0 = 0 ∧ ∑ z, H z = 0 ∧ ∑ z, H z^2 = (Fintype.card K:ℝ) ∧
        ∑ κ ∈ univ.erase (0:K), corr H κ = 0 ∧
        (Fintype.card K:ℝ)^2 ≤ ∑ κ ∈ univ.erase (0:K), corr H κ ^ 2 := by
  filter_upwards [degree_spec] with m h
  intro K _ _ _ _ hK
  rw [← hK] at h
  obtain ⟨cf,cg,odd,lo,hi⟩ := h
  let f : Equiv.Perm K := Equiv.ofBijective _ (power_bijective (by omega) cf)
  let g : Equiv.Perm K := Equiv.ofBijective _ (power_bijective (by omega) cg)
  have hm (x y : K) : f (x*y) = f x * f y := mul_pow x y _
  have hg (x : K) : f x = x * g x := by
    change x ^ degree m = x * x ^ (degree m - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  obtain ⟨c,nz,root⟩ := power_singleton_fiber f g hg (fun _ => rfl) odd hi
  obtain ⟨a,ha,uniq⟩ := root
  have iff (x : K) : x + f x + c = 0 ↔ x = a := ⟨uniq x,fun e => e.symm ▸ ha⟩
  exact ⟨f,g,c,fun _ => rfl,fun _ => rfl,nz,⟨a,ha,uniq⟩,fiberExcess_zero _ iff,
    sum_fiberExcess _,sum_sq_fiberExcess f g hm hg c,return_moments f g hm hg c a iff⟩

/-- The chosen powers and the singleton fiber give the two-word permutation
with the claimed one-step norm and a large error after one step. -/
theorem word_family :
    ∀ᶠ m : ℕ in atTop, ∀ K : Type*, ∀ [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
      [Module (ZMod 2) K], Fintype.card K = 2^m →
      ∃ c : K, c ≠ 0 ∧ (∃! x, x + x ^ degree m + c = 0) ∧
        ∀ κ : K, κ ≠ 0 → ∃ P : Equiv.Perm (K × K),
          (∀ x y, P (x,y) = if y = 0 then (0,x ^ degree m) else
            (κ * y ^ degree m, x * y ^ (degree m - 1) + c * y ^ degree m)) ∧
          poweredNorm P 1 = 1 ∧ (Fintype.card K : ℝ) / (Fintype.card K + 1) ≤ worst P 1 := by
  filter_upwards [word_parameters, degree_spec] with m params spec
  intro K _ _ _ _ _ hK
  obtain ⟨f,g,c,hf,_,nz,root,_⟩ := params K hK
  have hd : 0 < degree m := lt_trans (by decide) spec.2.2.2.1
  have zero : f 0 = 0 := (hf 0).trans (zero_pow hd.ne')
  refine ⟨c,nz,by simpa only [hf] using root,?_⟩
  intro κ hκ
  refine ⟨perm f zero hκ c,?_,norm_one f zero hκ c,worst_one_lower f zero hκ c⟩
  intro x y
  by_cases hy : y = 0
  · simp [perm,hy,zero,hf x]
  have eq : y ^ degree m / y = y ^ (degree m - 1) := by
    rw [div_eq_iff hy, ← pow_succ, Nat.sub_add_cancel hd]
  simp [perm,hy,hf,eq]

end KeyAlternating.Homogeneous
