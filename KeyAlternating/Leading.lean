import KeyAlternating.Tracking

/-!
# The leading coordinates of the state

The two parities use different coordinates. Their sizes at entry give the two powers
of the word count in the bounds for statistical distance.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K I Y : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]
    [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I] [NormedAddCommGroup Y]
local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)
variable (e : K) (bit : I) (ℓ : Dual (ZMod 2) K) (s : ℝ)

/-- The two coordinates for even dimension. -/
noncomputable def evenLead (v : State K I) : Fin 2 → ℝ := ![v.mean, v.h e 0]

/-- The signed difference of the two columns. -/
noncomputable def contrast (v : State K I) :=
  (∑ i, bitSign ℓ i * (v.h i 0 - v.h i bit)) / (2*s)

/-- The six coordinates for odd dimension. -/
noncomputable def oddLead (v : State K I) : Fin 6 → ℝ :=
  ![v.mean, v.h e bit, v.h 0 bit, v.h e 0, contrast bit ℓ s v, v.E 0]

lemma even_smul (t : ℝ) (v : Fin 2 → ℝ) : evenMap (t • v) = t • evenMap v := by
  funext i
  fin_cases i <;> simp [evenMap] <;> ring

lemma odd_smul (t : ℝ) (v : Fin 6 → ℝ) : oddMap (t • v) = t • oddMap v := by
  funext i
  fin_cases i <;> simp [oddMap] <;> ring

namespace Channels

variable (C : Channels K I) {s : ℝ} (a : K × K × I)

lemma mean_initial (ha : a ≠ 0) (hs : 0 < s) : |(C.state s a 0).mean| ≤ 4*s := by
  have hr : 0 < r := by positivity
  have hl : 0 < l := by positivity
  rw [State.mean, abs_div, abs_of_pos (by positivity : 0 < l*r), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => (C.initial s a ha hs z b).2.1)).trans ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma contrast_initial (ha : a ≠ 0) (hs : 0 < s) :
    |contrast bit ℓ s (C.state s a 0)| ≤ 2*r := by
  have point (i : K) :
      |bitSign ℓ i * ((C.state s a 0).h i 0 - (C.state s a 0).h i bit)| ≤ 2*s + 2*s := by
    have h : |bitSign ℓ i| = 1 := by unfold bitSign; split_ifs <;> norm_num
    rw [abs_mul, h, one_mul]
    exact (abs_sub _ _).trans (add_le_add (C.initial s a ha hs i 0).2.2.2
      (C.initial s a ha hs i bit).2.2.2)
  rw [contrast, abs_div, abs_of_pos (by positivity : 0 < 2*s), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => point i).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma E_sum (ha : a ≠ 0) (k : ℕ) : ∑ b, (C.state s a k).E b = 0 := by
  simp only [state, enter, row]
  rw [sum_comm]
  refine Eq.trans ?_ (C.centered a ha k)
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- The two leading coordinates give the size and exit bounds for even dimension. -/
theorem tracks_even (F : Update (Fin 2 → ℝ) Y (ArraySpace K I × ArraySpace K I) (ArraySpace K I))
    (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I = 1)
    {D : ℝ} (h : F.Bounds D (1/s)) (hm : F.main = evenMap)
    (ho : ∀ a, a ≠ 0 → F.Orbit (fun j => evenLead e (C.state s a j))
      (fun j => (C.state s a j).data s) (fun j => arrayCoord s (C.state s a j).h)) :
    Tracks C.P evenMap (Update.constant D) (16*D) r s 1 := by
  have hs' : 0 < s := by linarith
  have hz (x : K × K × I) (hx : x ≠ 0) :
      ‖evenLead e (C.state s x 0)‖ ≤ 4*s^Fintype.card I := by
    rw [hl, pow_one]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact C.mean_initial x hx hs'
    · exact (C.initial s x hx hs' e 0).2.2.2.trans (by linarith)
  have hE (x : K × K × I) (hx : x ≠ 0) (k : ℕ) (b : I) :
      |(C.state s x k).E b| ≤ ‖evenLead e (C.state s x k)‖ := by
    have hh : ({b} : Finset I) = univ := eq_univ_of_card _ (by simp [hl])
    have h₀ := C.E_sum (s := s) x hx k
    rw [← hh, sum_singleton] at h₀
    rw [h₀, abs_zero]
    exact norm_nonneg _
  simpa only [hl,hm] using C.tracks F (evenLead e) hs hsq (by omega) h
    (by rw [hm]; exact even_smul) hz hE ho

/-- The six leading coordinates give the size and exit bounds for odd dimension. -/
theorem tracks_odd (F : Update (Fin 6 → ℝ) Y (ArraySpace K I × ArraySpace K I) (ArraySpace K I))
    (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I = 2)
    {D : ℝ} (h : F.Bounds D (1/s)) (hm : F.main = oddMap)
    (ho : ∀ a, a ≠ 0 → F.Orbit (fun j => oddLead e bit ℓ s (C.state s a j))
      (fun j => (C.state s a j).data s) (fun j => arrayCoord s (C.state s a j).h)) :
    Tracks C.P oddMap (Update.constant D) (16*D) r s 2 := by
  have hs' : 0 < s := by linarith
  have hz (x : K × K × I) (hx : x ≠ 0) :
      ‖oddLead e bit ℓ s (C.state s x 0)‖ ≤ 4*s^Fintype.card I := by
    rw [hl, hsq]
    have h₁ : 4*s ≤ 4*r := by nlinarith
    have h₂ : 2*s ≤ 4*r := by linarith
    have h₃ : 2*r ≤ 4*r := by linarith
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (C.mean_initial x hx hs').trans h₁
    · exact (C.initial s x hx hs' e bit).2.2.2.trans h₂
    · exact (C.initial s x hx hs' 0 bit).2.2.2.trans h₂
    · exact (C.initial s x hx hs' e 0).2.2.2.trans h₂
    · exact (C.contrast_initial bit ℓ x hx hs').trans h₃
    · exact (C.initial s x hx hs' e 0).1.trans h₃
  have hE (x : K × K × I) (hx : x ≠ 0) (k : ℕ) (b : I) :
      |(C.state s x k).E b| ≤ ‖oddLead e bit ℓ s (C.state s x k)‖ := by
    have h₀ : |(C.state s x k).E 0| ≤ ‖oddLead e bit ℓ s (C.state s x k)‖ :=
      norm_le_pi_norm _ (5 : Fin 6)
    by_cases hb : b = 0
    · rwa [hb]
    have hh : ({b,0} : Finset I) = univ := eq_univ_of_card _ (by simp [hl,hb])
    have hz := C.E_sum (s := s) x hx k
    rw [← hh, sum_pair hb] at hz
    rwa [eq_neg_of_add_eq_zero_left hz, abs_neg]
  simpa only [hl,hm] using C.tracks F (oddLead e bit ℓ s) hs hsq (by omega) h
    (by rw [hm]; exact odd_smul) hz hE ho

end Channels
end KeyAlternating.Fast
