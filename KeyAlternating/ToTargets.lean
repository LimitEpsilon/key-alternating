import KeyAlternating.GroupBounds
import KeyAlternating.Construction

/-!
# Walsh coefficients from the adjusted signs

The bit sign specifies a bit function for any nonzero bit mask.
Each Walsh coefficient has error at most 32 after combining the groups.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) {bit : I}
    {e : K} {A : Tag K} {s : ℝ}
local notation "r" => (Fintype.card K : ℝ)
local notation "X" => (phase hK e id)

lemma sign_bit (A : Tag K) (hb : bit ≠ 0) :
    ∃ g : K → I, ∀ x, (chi (d bit (g x)):ℝ) = A.τ x := by
  have nz : d bit ≠ 0 := by simpa using d.injective.ne hb
  have ex : ∃ i, d bit i ≠ 0 := by
    by_contra! h
    exact nz (LinearMap.ext h)
  obtain ⟨i,hi⟩ := ex
  refine ⟨fun x => if A.τ x = 1 then 0 else i,fun x => ?_⟩
  obtain ⟨b,hb⟩ := pm_cases (A.sign x)
  cases b <;> norm_num [← hb,pm,chi,hi]

theorem Tag.Ready.targets (g : K → I) (st : ∀ x, (chi (d bit (g x)):ℝ) = A.τ x)
    (h : Tag.Ready X e s A) : OddTargets hK d A.F g e bit s 32 := by
  have hx : Sign X := phase_abs hK e id
  have zero : Even.psi hK 0 = 1 := by simp [Even.psi,chi]
  have e₀ := h.tag false
  have e₁ := h.tag true
  have c₀ := h.inv 0
  have c₁ := h.inv 1
  have c₂ := h.inv 2
  norm_num [Tag.cError,Tag.invError,Tag.corr,Tag.endpoint,Tag.coord,phase] at e₀ e₁ c₀ c₁ c₂
  refine ⟨h.gap,?_,?_,?_,?_,?_,?_⟩
  · simp only [tagAmplitude,map_zero,LinearMap.zero_apply,show chi 0 = 1 by rfl,
      Int.cast_one,one_mul,Even.psi_add,Int.cast_mul,mul_comm (Even.psi hK (e * A.F _) : ℝ)]
    exact e₀.trans (by norm_num : (8:ℝ) ≤ 32)
  · rintro i (rfl|rfl) j (rfl|rfl) <;>
      simp only [tagAmplitude,st,zero_mul,zero_add,add_zero,Even.psi_add,zero,Int.cast_one,
        Int.cast_mul,mul_one]
    · simpa only [mul_one] using h.amplitudes hx (fun _ _ => 1) (by simp) rfl
    · exact h.amplitudes hx (fun a _ => a) (fun _ _ ha _ => ha) rfl
    · exact h.amplitudes hx (fun _ b => b) (fun _ _ _ hb => hb) rfl
    · exact h.amplitudes hx (fun a b => b*a) (fun _ _ ha hb => by rw [abs_mul,ha,hb,one_mul]) (one_mul _)
  · simp only [forward,tagCharacter,map_zero,LinearMap.zero_apply,show chi 0 = 1 by rfl,
      Int.cast_one,one_mul]
    exact e₁.trans (by norm_num : (8:ℝ) ≤ 32)
  · rintro i (rfl|rfl)
    · simp only [forward,tagCharacter,st,zero_mul,zero,Int.cast_one,mul_one]
      simpa only [mul_one] using h.correlations hx (fun _ => 1) (by simp) rfl
    · simp only [forward,tagCharacter,st,mul_mul_mul_comm (A.τ _) (Even.psi hK _ : ℝ) (A.τ _)]
      exact h.correlations hx id (fun _ ha => ha) rfl
  · simp only [backward,forward,tagCharacter,map_zero,LinearMap.zero_apply,
      show chi 0 = 1 by rfl,Int.cast_one,one_mul]
    exact c₀.trans (by norm_num : (8:ℝ) ≤ 32)
  · rintro j (rfl|rfl) <;>
      simp only [backward,forward,tagCharacter,Function.comp_apply,st,zero_mul,zero,Int.cast_one,
        mul_one,mul_comm (A.τ _) (Even.psi hK _ : ℝ)]
    · exact c₁.trans (by norm_num : (8:ℝ) ≤ 32)
    · exact c₂.trans (by norm_num : (8:ℝ) ≤ 32)

end KeyAlternating.Fast
