import KeyAlternating.PatternFibers

/-!
# Initial tags and signs in odd dimension

First choose a scaled inversion that splits each trace half into four classes.
The inverse has the same classes, since scaled inversion is an involution.
Then choose a cubic sign that splits all classes in both directions.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

noncomputable def pm (i : Bool) : ℝ := if i then -1 else 1

lemma pm_abs (i : Bool) : |pm i| = 1 := by cases i <;> norm_num [pm]

lemma pm_cases {x : ℝ} (hx : |x| = 1) : ∃ i, pm i = x := by
  have eq : x^2 = (1:ℝ)^2 := by rw [← sq_abs x,hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

noncomputable def halfSet (X : K → ℝ) (i : Bool) := univ.filter fun x => X x = pm i

noncomputable def tripleSet (e : K) (X C : K → ℝ) (i j k : Bool) :=
  splitPair (halfSet X i) C (fun x => C (x+e)) (pm j) (pm k)

noncomputable def patternSet (e : K) (X C τ : K → ℝ) (i j k u v : Bool) :=
  splitPair (tripleSet e X C i j k) τ (fun x => τ (x+e)) (pm u) (pm v)

/-- In each direction the five signs have nearly uniform counts. -/
def Flat (e : K) (X C τ : K → ℝ) (s : ℝ) : Prop :=
  ∀ i j k u v, |32*(#(patternSet e X C τ i j k u v):ℝ) - r| ≤ 1200*s

variable {s : ℝ} {e : K} (he : e ≠ 0)
local notation "X" => (phase hK e id)

include hn he in
lemma trace_half (i : Bool) : 2*(#(halfSet X i):ℝ) = r := by
  have zero : ∑ x, X x = 0 := by
    simp [phase,← Int.cast_sum,Even.sum_psi_mul hK hn,he]
  have point (x : K) : 2*(if X x = pm i then (1:ℝ) else 0) = 1+pm i*X x := by
    obtain ⟨b,hb⟩ := pm_cases (phase_abs hK e id x)
    rw [← hb]
    cases b <;> cases i <;> norm_num [pm]
  have h := sum_congr (s₁ := univ) rfl fun x _ => point x
  simp only [← mul_sum,sum_boole,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    zero,mul_zero,add_zero] at h
  exact h

include hn he in
lemma choose_scale (hs : 0 < s) (hsq : s^2 = r) (hr : 2 ≤ r) :
    ∃ (b : K) (hb : b ≠ 0), ∀ i j k,
      |8*(#(tripleSet e X (X ∘ scaledInv hb) i j k):ℝ) - r| ≤ 240*s := by
  let p := fun _ : Bool => Even.invPerm K
  let q := fun _ : Bool => (Equiv.addRight e).trans (Even.invPerm K)
  have h (i : Bool) : Few (fun x => p i x + q i x) := by
    intro t
    have le := scaled_count hK hn (one_ne_zero : (1:K) ≠ 0) he t
    refine le_trans (card_le_card ?_) (le.trans (by decide : 4 ≤ 16))
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by
      simp only [scaledInv,Equiv.trans_apply,Equiv.mulLeft₀_apply,one_mul]
      exact (mem_filter.mp hx).2⟩
  obtain ⟨a,ha,good⟩ := choose_split hK hn (halfSet X) (fun i => p i) (fun i => q i)
    (by simp) hr (fun i => few_inj _) (fun i => few_inj _) h
  have hb := div_ne_zero ha he
  refine ⟨a/e,hb,fun i j k => ?_⟩
  have eq (x : K) : (X ∘ scaledInv hb) x = (Even.psi hK (a*x⁻¹):ℝ) := by
    change (Even.psi hK (e*(a/e*x⁻¹)):ℝ) = _
    rw [← mul_assoc,mul_div_cancel₀ _ he]
  have z := split_size hK (halfSet X) (fun i => p i) (fun i => q i)
    hs hsq (good i) (pm_abs j) (pm_abs k)
  have e₁ : X ∘ scaledInv hb = phase hK a (p i) := funext eq
  have e₂ : (fun x => (X ∘ scaledInv hb) (x+e)) = phase hK a (q i) :=
    funext fun x => eq (x+e)
  unfold tripleSet
  rw [e₂,e₁,abs_le]
  constructor <;> linarith only [abs_le.mp z, trace_half hK hn he i]

lemma scaled_symm {b : K} (hb : b ≠ 0) : (scaledInv hb).symm = scaledInv hb := by
  ext x
  apply (scaledInv hb).injective
  rw [Equiv.apply_symm_apply]
  change x = b*(b*x⁻¹)⁻¹
  rw [mul_inv,inv_inv,← mul_assoc,mul_inv_cancel₀ hb,one_mul]

include hn he in
/-- Both pattern counts follow from a single choice of the cubic coefficient. -/
theorem initial_odd (hs : 0 < s) (hsq : s^2 = r) (hr : 2 ≤ r) :
    ∃ (b γ : K) (hb : b ≠ 0), γ ≠ 0 ∧
      Flat e X (X ∘ scaledInv hb) (cubic hK γ) s ∧
      Flat e X (X ∘ (scaledInv hb).symm) (cubic hK γ ∘ (scaledInv hb).symm) s := by
  obtain ⟨b,hb,good⟩ := choose_scale hK hn he hs hsq hr
  let F := scaledInv hb
  let J := Bool × Bool × Bool × Bool
  let S := fun j : J => tripleSet e X (X ∘ F) j.2.1 j.2.2.1 j.2.2.2
  let R := fun i : Bool => if i then F else Equiv.refl K
  let p := fun (j : J) x => (R j.1 x)^3
  let q := fun (j : J) x => (R j.1 (x+e))^3
  have pq (j : J) : Few (p j + q j) := by
    rcases j with ⟨i,j⟩
    cases i
    · exact few_forward he
    · exact few_backward hK hn hb he
  obtain ⟨γ,hγ,hcost⟩ := choose_split hK hn S p q (by simp [J]) hr
    (fun j => few_cubes (R j.1)) (fun j => few_cubes ((Equiv.addRight e).trans (R j.1))) pq
  have both (z : Bool) : Flat e X (X ∘ F) (cubic hK γ ∘ R z) s := by
    intro i j k u v
    have h := split_size hK S p q hs hsq (hcost (z,i,j,k)) (pm_abs u) (pm_abs v)
    change |4*(#(patternSet e X (X ∘ F) (cubic hK γ ∘ R z) i j k u v):ℝ) -
      #(tripleSet e X (X ∘ F) i j k)| ≤ _ at h
    have base : |8*(#(tripleSet e X (X ∘ F) i j k):ℝ)-r| ≤ 240*s := good i j k
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp base]
  exact ⟨b,γ,hb,hγ,both false,by rw [scaled_symm]; exact both true⟩

end KeyAlternating.Fast
