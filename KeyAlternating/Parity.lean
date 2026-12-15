import KeyAlternating.System

/-!
# The concrete update for each parity

The two coordinates in even dimension recover all exceptional entries.
The six coordinates in odd dimension also recover the alternating constant and its next value.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (s : ℝ)
    (C : Channels K I)
local notation "r" => (Fintype.card K : ℝ)

def evenInput (z : Fin 2 → ℝ) : Input I :=
  ⟨z 0, fun _ => 0, fun _ => z 1, fun _ => 0, fun _ => 0⟩

def evenOutput (u : Output I) : Fin 2 → ℝ :=
  ![u.p, u.h true 0]

def oddInput (z : Fin 6 → ℝ) : Input I :=
  ⟨z 0, fun b => if b = 0 then 0 else z 2, fun b => if b = 0 then z 1 else z 3,
    fun b => if b = 0 then z 5 else -z 5, fun b => if b = 0 then z 4 else -z 4⟩

def oddOutput (u : Output I) : Fin 6 → ℝ :=
  ![u.p, u.h true bit, u.h false bit, u.h true 0, u.A, u.M 0]

lemma decode_even (hs : 0 < s) (hl : Fintype.card I = 1) (a : K × K × I)
    (ha : a ≠ 0) (j : ℕ) :
    evenInput (I := I) (evenLead e (C.state s a j)) = (C.state s a j).input ℓ e bit s := by
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hl.le
  have : Unique I := uniqueOfSubsingleton 0
  have hm (b : I) : (C.state s a j).E b = 0 :=
    enter_even C.B C.χ C.phase C.U s _ (C.centered a ha j) b
  have all (b : I) : b = 0 := Subsingleton.elim _ _
  have h₀ := C.origin s a ha hs j
  simp only [evenInput, evenLead, State.input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, all, sub_self, mul_zero, sum_const_zero, zero_div]
  have h : (C.state s a j).h 0 = fun _ => 0 := by funext b; rw [all b, h₀]
  rw [h, funext hm]

lemma bit_cases (hl : Fintype.card I = 2)
    (flip : ∀ (f : I → ℝ) b, f b + f (b+bit) = 2 / (Fintype.card I : ℝ) * ∑ c, f c) :
    bit ≠ 0 ∧ ∀ b, b = 0 ∨ b = bit := by
  have hb : bit ≠ 0 := by
    intro h
    have p := flip (fun b => if b = 0 then 1 else 0) 0
    norm_num [hl,h] at p
  refine ⟨hb,fun b => ?_⟩
  have all : ({0,bit} : Finset I) = univ := eq_univ_of_card _ (by simp [Ne.symm hb,hl])
  simpa using (show b ∈ ({0,bit} : Finset I) by rw [all]; exact mem_univ _)

lemma decode_odd (hs : 0 < s) (hl : Fintype.card I = 2)
    (flip : ∀ (f : I → ℝ) b, f b + f (b+bit) = 2 / (Fintype.card I : ℝ) * ∑ c, f c)
    (a : K × K × I) (ha : a ≠ 0) (j : ℕ) :
    oddInput (I := I) (oddLead e bit ℓ s (C.state s a j)) = (C.state s a j).input ℓ e bit s := by
  obtain ⟨hb,all⟩ := bit_cases bit hl flip
  let v := C.state s a j
  have hm : v.E 0 + v.E bit = 0 := by
    simpa only [v, Channels.state, zero_add] using enter_centered bit C.B C.χ C.phase C.U flip s _
      (C.centered a ha j) 0
  have h₀ : v.h 0 0 = 0 := C.origin s a ha hs j
  have h₁ : v.E bit = -v.E 0 := by linarith
  change oddInput (oddLead e bit ℓ s v) = v.input ℓ e bit s
  simp [oddInput, oddLead, State.input]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext b <;> rcases all b with rfl | rfl <;>
    simp [h₀,h₁,hb,two_add_self,contrast]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- For the even update only the bounds on the maps remain to be checked. -/
theorem concrete_even (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I = 1)
    (he : ℓ e = 1) (ord : C.Ordered ℓ e bit he) (hu : C.U = tagKernel d hK F g)
    {D : ℝ} (bounds : (system hK d F g ℓ e bit s C evenMap evenInput evenOutput).Bounds D (1/s)) :
    Tracks C.P evenMap (Update.constant D) (16*D) r s 1 := by
  have hs' : 0 < s := by linarith
  apply C.tracks_even e _ hs hsq hl bounds rfl
  intro a ha
  exact system_orbit hK d F g ℓ e bit s C evenMap evenInput evenOutput hs' hsq he ord hu
    a ha (evenLead e) (decode_even ℓ e bit s C hs' hl a ha) (fun _ => rfl)

/-- For the odd update only the bounds on the maps remain to be checked. -/
theorem concrete_odd (hs : 1 ≤ s) (hsq : s^2 = r) (hl : Fintype.card I = 2)
    (he : ℓ e = 1) (ord : C.Ordered ℓ e bit he) (hu : C.U = tagKernel d hK F g)
    {D : ℝ} (bounds :
      (system hK d F g ℓ e bit s C oddMap oddInput (oddOutput bit)).Bounds D (1/s)) :
    Tracks C.P oddMap (Update.constant D) (16*D) r s 2 := by
  have hs' : 0 < s := by linarith
  apply C.tracks_odd e bit ℓ _ hs hsq hl bounds rfl
  intro a ha
  exact system_orbit hK d F g ℓ e bit s C oddMap oddInput (oddOutput bit) hs' hsq he ord hu
    a ha (oddLead e bit ℓ s) (decode_odd ℓ e bit s C hs' hl ord.flip a ha) (fun _ => rfl)

end KeyAlternating.Fast
