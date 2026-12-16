import KeyAlternating.Gap

/-!
# Quadratic APN permutations

Each nonzero derivative of a quadratic permutation takes values in an affine
subspace missing zero. A linear form separates it from zero. For an APN
permutation every fiber has size at most two, so the derivative must fill
the whole half-space where this form is one.
-/

open Finset

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A function of algebraic degree at most two has affine first derivatives. -/
def Quadratic (P : Equiv.Perm V) : Prop :=
  ∀ a : V, ∃ L : V →ₗ[ZMod 2] V, ∀ x, P (x+a) - P x = L x + (P a - P 0)

variable {P : Equiv.Perm V}

/-- A quadratic map plus an affine term has affine first derivatives. -/
lemma quadratic_of_map (Q : QuadraticMap (ZMod 2) V V) (L : V →ₗ[ZMod 2] V) (c : V)
    (h : ∀ x, P x = Q x + L x + c) : Quadratic P := by
  intro a
  refine ⟨Q.polarBilin a,fun x => ?_⟩
  simp only [h, map_add, map_zero, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, add_comm a x]
  abel

/-- The translate of the linear image misses zero by injectivity of the permutation. -/
lemma Quadratic.separate (hq : Quadratic P) {a : V} (ha : a ≠ 0) :
    ∃ φ : Module.Dual (ZMod 2) V, φ ≠ 0 ∧ ∀ x, φ (P (x+a) - P x) = 1 := by
  obtain ⟨L,hL⟩ := hq a
  have out : P a - P 0 ∉ LinearMap.range L := by
    rintro ⟨x,hx⟩
    have h : P (x+a) - P x = 0 := by rw [hL,hx,two_add_self]
    exact ha (add_eq_left.mp (P.injective (sub_eq_zero.mp h)))
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem out
  refine ⟨φ,fun h => hφ (by rw [h]; rfl),fun x => ?_⟩
  have hz : φ (L x) = 0 := hker (LinearMap.mem_range_self L x)
  rw [hL,map_add,hz,zero_add,ZMod2_eq_one_of_ne_zero hφ]

variable [Fintype V] [DecidableEq V]

/-- For a quadratic APN permutation the separating forms witness crookedness. -/
theorem Quadratic.crooked (hq : Quadratic P) (hapn : APN P) : Crooked P := by
  intro a ha
  obtain ⟨φ,hφ,h⟩ := hq.separate ha
  let S := univ.filter fun b => φ b = 1
  have hcard : 2 * #S = Fintype.card V := by
    exact_mod_cast card_eq_one hφ
  have hsum : ∑ b ∈ S, ddt P a b = ∑ _b ∈ S, 2 := by
    have off (b : V) (hb : b ∉ S) : ddt P a b = 0 := by
      rw [ddt,card_eq_zero,filter_eq_empty_iff]
      rintro x _ rfl
      exact hb (mem_filter.mpr ⟨mem_univ _,h x⟩)
    have row := sum_ddt_right P a
    rw [← sum_add_sum_compl S,sum_eq_zero (fun b hb => off b (mem_compl.mp hb)),add_zero] at row
    rw [row,sum_const,smul_eq_mul,mul_comm,hcard]
  have full := (sum_eq_sum_iff_of_le (fun b (_ : b ∈ S) => hapn a ha b)).mp hsum
  refine ⟨φ,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact h x
  · intro hb
    have pos : 0 < ddt P a b := by rw [full b (mem_filter.mpr ⟨mem_univ _,hb⟩)]; decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    exact ⟨x,(mem_filter.mp hx).2⟩

/-- Every quadratic APN permutation attains the one-step bound. -/
theorem Quadratic.star (hq : Quadratic P) (hapn : APN P) : Star P :=
  (hq.crooked hapn).star

end KeyAlternating
