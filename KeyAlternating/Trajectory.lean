import KeyAlternating.Channels
import KeyAlternating.Recurrence

/-!
# The state of the difference chain

At each step the arrays represent the centered error of the actual chain.
The bounds at entry hold for every nonzero starting difference.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

local notation "𝔽" => ZMod 2
variable {K I : Type*} [AddCommGroup K] [Module 𝔽 K] [Fintype K] [DecidableEq K]
    [AddCommGroup I] [Module 𝔽 I] [Fintype I] [DecidableEq I]
local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- The character tests of the difference kernel in the order of the output masks. -/
structure Channels (K I : Type*) [AddCommGroup K] [Module 𝔽 K] [Fintype K] [DecidableEq K]
    [AddCommGroup I] [Module 𝔽 I] [Fintype I] [DecidableEq I] where
  P : Equiv.Perm (K × K × I)
  d : (K × K × I) ≃+ Dual 𝔽 (K × K × I)
  S : (K × K × I) ≃+ (K × K × I)
  B : K ≃+ K
  χ : K → ℝ
  ξ : K → ℝ
  phase : K → I → ℝ
  U : I → K → K → ℝ
  signs : ∀ i b, |χ i| ≤ 1 ∧ ξ i ^ 2 = 1 ∧ |phase i b| ≤ 1
  pos : ∀ b i j, 0 ≤ U b i j
  rows : ∀ b i, ∑ j, U b i j = 1
  step : ∀ x i j b,
    (Fintype.card K : ℝ) * ∑ y, kernel P x y * (chi (d (S.symm (i,j,b)) y) : ℝ) =
      maskStep B χ phase U ξ (fun u v w => chi (d (u,v,w) x)) i j b

section Field
variable {X : Type*} [Field X] [Fintype X] [DecidableEq X] [CharP X 2] [Module 𝔽 X]
    {n : ℕ} (hX : Fintype.card X = 2^n) (hn : n ≠ 0)
    (d : I ≃+ Dual 𝔽 I) (hd : ∀ i x, d i x = d x i)
    (F : Equiv.Perm X) (g : X → I) (B : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (S : (X × X × I) ≃+ (X × X × I))

/-- The repeated multiplier gives the required step for every linear order of the masks. -/
noncomputable def repeatedChannels : Channels X I where
  P := repeated F g (transposeMap (traceDual hX hn) B) ha c
    (transposeMap (pairDual (traceDual hX hn) (pairDual (traceDual hX hn) d)) S)
  d := pairDual (traceDual hX hn) (pairDual (traceDual hX hn) d)
  S := S
  B := B
  χ j := Even.psi hX (a*j)
  ξ i := Even.psi hX (i*(F 0 + F a))
  phase := tagPhase d hX g c a
  U := tagKernel d hX F g
  signs := by
    intro i b
    have h (x : 𝔽) : |(chi x : ℝ)| = 1 := by unfold chi; split_ifs <;> norm_num
    simp only [tagPhase, Even.psi, abs_mul, h, ← sq_abs (a := (chi _ : ℝ))]
    norm_num
  pos := fun _ _ _ => sq_nonneg _
  rows := tagKernel_row d hX hn F g
  step := test_step d hX hn F g _ ha c S hd B (adjoint_psi hX hn B)
end Field

namespace Channels
variable (C : Channels K I) (s : ℝ) (a : (K × K × I))

/-- The arrays at index `k` represent the error after `k+1` steps. -/
noncomputable def state (k : ℕ) :=
  enter C.B C.χ C.phase C.U s (fun i j b => error C.d.toEquiv C.P r a k (i,j,b) / r)

/-- The input to each step has sum 0 in Walsh coordinates. -/
lemma centered (ha : a ≠ 0) (k : ℕ) :
    ∑ i, ∑ j, ∑ b, error C.d.toEquiv C.P r a k (i,j,b) / r = 0 := by
  have h := invert C.d.toEquiv (fun x => diffLaw C.P k a x - unifNZ (K × K × I) x) 0
  simp only [map_zero, show chi 0 = 1 by rfl, Int.cast_one, mul_one,
    diffLaw_zero_of_ne C.P k ha, unifNZ, ite_true, sub_self, mul_zero,
    Fintype.sum_prod_type] at h
  simp only [error, ← sum_div, ← mul_sum, unifNZ]
  rw [h, mul_zero, zero_div]

/-- Each test commutes with a weighted sum over input differences. -/
private lemma combine (p : K × K × I → ℝ) (f : K × K × I → K → K → I → ℝ)
    (i j : K) (b : I) :
    maskStep C.B C.χ C.phase C.U C.ξ (fun u v w => ∑ x, p x * f x u v w) i j b =
      ∑ x, p x * maskStep C.B C.χ C.phase C.U C.ξ (f x) i j b := by
  simp only [maskStep,row,signedRow]
  split
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by ring
  · simp only [mul_sum,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
    congr 2
    · congr 1
      · simp_rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset (K × K × I)))]
        rw [sum_comm]
      · rw [sum_comm]
    · rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by ring

/-- Reading the state gives the scaled error at every mask. -/
theorem read_state (hs : 0 < s) (k : ℕ) (i j : K) (b : I) :
    (C.state s a k).read C.ξ s i j b =
      error C.d.toEquiv C.P r a (k+1) (C.S.symm (i,j,b)) / r := by
  let p := fun x => diffLaw C.P k a x - unifNZ (K × K × I) x
  let q := fun x => r^k * p x / r
  have hr : r ≠ 0 := by positivity
  have coe (v : K × K × I) : C.d.toEquiv v = C.d v := rfl
  have test (u v : K) (w : I) :
      error C.d.toEquiv C.P r a k (u,v,w) / r = ∑ x, q x * (chi (C.d (u,v,w) x) : ℝ) := by
    simp only [error,transform,mul_sum,q,p,div_mul_eq_mul_div,mul_assoc,coe,sum_div]
  rw [state,read_enter _ _ _ _ hs]
  simp only [test]
  rw [combine C q (fun x u v w => (chi (C.d (u,v,w) x) : ℝ))]
  simp_rw [← C.step]
  have law (y) : diffLaw C.P (k+1) a y - unifNZ (K × K × I) y =
      ∑ x, p x * kernel C.P x y := by
    simp only [p,sub_mul,sum_sub_distrib,unifNZ_stationary,diffLaw]
  simp only [error,transform,law,coe,sum_mul,mul_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  unfold q
  rw [pow_succ]
  field_simp

/-- The update of the state uses only the previous arrays. -/
theorem next_state (hs : 0 < s) (k : ℕ) :
    C.state s a (k+1) = enter C.B C.χ C.phase C.U s (fun i j b =>
      let m := C.S (i,j,b)
      (C.state s a k).read C.ξ s m.1 m.2.1 m.2.2) := by
  simp only [read_state C s a hs, Prod.mk.eta, AddEquiv.symm_apply_apply]
  rfl

/-- The bounds at entry are uniform in the starting difference. -/
theorem initial (ha : a ≠ 0) (hs : 0 < s) (z : K) (b : I) :
    let v := C.state s a 0
    |v.E b| ≤ 2*r ∧ |v.p z b| ≤ 4*s ∧ |v.q z b| ≤ 4*s ∧ |v.h z b| ≤ 2*s := by
  refine enter_bounds _ _ _ _ hs _ ?_ (fun j => (C.signs j 0).1)
    (fun i b => (C.signs i b).2.2) C.pos (fun b i => (C.rows b i).le) z b
  intro i j u
  rw [abs_div, abs_of_pos (by positivity : 0 < r)]
  exact div_le_div_of_nonneg_right (initial_error _ _ _ ha _) (by positivity)

/-- The zero mask is zero at every step because both laws have mass 1. -/
theorem origin (ha : a ≠ 0) (hs : 0 < s) (k : ℕ) : (C.state s a k).h 0 0 = 0 := by
  have hN : 1 < (Fintype.card (K × K × I) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨0, a, Ne.symm ha⟩
  have h := C.read_state s a hs k 0 0 0
  rw [State.read, ite_eq_left rfl] at h
  change _ = error C.d.toEquiv C.P r a (k+1) (C.S.symm 0) / r at h
  have d0 : C.d.toEquiv 0 = 0 := C.d.map_zero
  simp only [map_zero, error, transform, d0, LinearMap.zero_apply, show chi 0 = 1 by rfl,
    Int.cast_one, mul_one, sum_sub_distrib, sum_diffLaw, sum_uniform hN, sub_self, mul_zero,
    zero_div] at h
  exact (div_eq_zero_iff.mp h).resolve_right hs.ne'

/-- The sum of squares of the arrays controls the statistical distance at the same step. -/
theorem exit_bound (hs : 0 < s) (hsq : s^2 = r) (hl : l ≤ 2) (k : ℕ)
    {u : ℝ} (hu : 0 ≤ u)
    (he : ∀ b, |(C.state s a k).E b| ≤ u)
    (hx : ∀ b, ∑ z, ((C.state s a k).p z b ^ 2 + (C.state s a k).q z b ^ 2) ≤ r*u^2)
    (hh : ∀ b, ∑ z, (C.state s a k).h z b ^ 2 ≤ r*u^2) :
    tv (diffLaw C.P (k+1) a) (unifNZ (K × K × I)) * r^(k+1) ≤ 2*r*u := by
  have hr : 0 < r := by positivity
  have en := (C.state s a k).energy_le C.ξ (fun i => (C.signs i 0).2.1) hsq hl he hx hh
  let f := error C.d.toEquiv C.P r a (k+1)
  have total : (∑ x, f x ^ 2) / r^2 ≤ 14*u^2 := by
    rw [← Equiv.sum_comp C.S.symm.toEquiv (fun x => f x ^ 2)]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm] at en
    have swap (i : K) : ∑ b, ∑ j, (C.state s a k).read C.ξ s i j b ^ 2 =
        ∑ j, ∑ b, (C.state s a k).read C.ξ s i j b ^ 2 := sum_comm
    simp only [swap] at en
    simp only [read_state C s a hs, div_pow, ← sum_div] at en
    exact en
  apply error_tv C.d.toEquiv C.P hr a (k+1) (by positivity)
  refine ((div_le_iff₀ (by positivity : 0 < r^2)).mp total).trans ?_
  nlinarith [sq_nonneg (r*u)]

/-- All five updates of the recurrence hold for the state of the difference chain. -/
theorem recurrence (ha : a ≠ 0) (hs : 0 < s)
    (ℓ : Dual 𝔽 K) (e : K) (bit : I) (he : ℓ e = 1)
    (hS : C.S = masks ℓ e bit he)
    (flip : ∀ (f : I → ℝ) (b : I), f b + f (b+bit) = 2 / l * ∑ c, f c)
    (hξ : ∀ i, C.ξ (i+e) = C.ξ i) (hχ : ∀ i, C.χ (i+e) = C.χ i)
    (hξ0 : C.ξ 0 = 1) (hχ0 : C.χ 0 = 1) (k : ℕ) :
    let v := C.state s a k
    let w := C.state s a (k+1)
    (∀ z b, z ≠ 0 →
      w.p z b = -firstRow ℓ e bit v b + rowForm ℓ e bit v C.ξ (fun _ => 1) (C.B z) b ∧
      w.q z b = 2 * C.phase z b * rowForm ℓ e bit v C.ξ C.χ (C.B z) b) ∧
    (∀ i b, w.h i b = ∑ j, C.U b i j * columnInput ℓ e bit v s b j) ∧
    w.mean = -(∑ b, firstRow ℓ e bit v b) / l ∧
    ∀ b, w.E b = (∑ i, bitSign ℓ i * (v.h i b - v.h i (b+bit))) / (2*s) := by
  let v := C.state s a k
  let f := ordered ℓ e bit v C.ξ s
  have hn : C.state s a (k+1) = enter C.B C.χ C.phase C.U s f := by
    rw [C.next_state s a hs k, hS]
    rfl
  have hf : ∑ i, ∑ j, ∑ b, f i j b = 0 := by
    have eq (i j : K) (b : I) : f i j b = error C.d.toEquiv C.P r a (k+1) (i,j,b) / r := by
      let m := C.S (i,j,b)
      have h : f i j b = v.read C.ξ s m.1 m.2.1 m.2.2 := by unfold m; rw [hS]; rfl
      rw [h, read_state C s a hs, Prod.mk.eta, show m = C.S (i,j,b) by rfl,
        AddEquiv.symm_apply_apply]
    simp only [eq]
    exact C.centered a ha (k+1)
  have hp (b : I) : v.p 0 b = 0 := by simp [v, state, enter]
  have hq (b : I) : v.q 0 b = 0 := by simp [v, state, enter]
  have hE (b : I) : v.E b + v.E (b+bit) = 0 :=
    enter_centered bit C.B C.χ C.phase C.U flip s _ (C.centered a ha k) b
  rw [hn]
  refine ⟨step_pq ℓ e bit C.B C.χ C.phase C.U v C.ξ he flip hE hp hq hξ hχ hξ0 hχ0 hs,
    step_h ℓ e bit C.B C.χ C.phase C.U v C.ξ he hE hp hq hξ hξ0 hs, ?_,
    step_E ℓ e bit C.B C.χ C.phase C.U v C.ξ he flip hE hp hq hξ hs
      ((ordered_total ℓ e bit v C.ξ he s).symm.trans hf)⟩
  have first (b : I) : s * row f 0 b = firstRow ℓ e bit v b := by
    simpa only [signedRow, one_mul, row, f, map_zero, hξ0, special, ite_true, zero_add,
      firstRow, add_assoc] using
      signedRow_ordered ℓ e bit he flip v hE hp hq C.ξ (fun _ => 1) hξ (fun _ => rfl) rfl hs 0 b
  rw [enter_mean _ _ _ _ C.B.bijective C.B.map_zero _ _ hf]
  simp only [first]
  rfl

end Channels
end KeyAlternating.Fast
