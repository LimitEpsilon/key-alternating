import KeyAlternating.Column
import KeyAlternating.Transfer
import KeyAlternating.Tests
import KeyAlternating.TagChoice
import KeyAlternating.Leading

/-!
# The component maps of the recurrence

The leading coordinates determine the exceptional entries in each channel.
The tests recover the half means and the remaining contributions to the next leading coordinates.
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
local notation "l" => (Fintype.card I : ℝ)

/-- The entries needed from the leading coordinates. The last field gives the next constant term. -/
structure Input (I : Type*) where
  p : ℝ
  H : I → ℝ
  T : I → ℝ
  M : I → ℝ
  A : I → ℝ

/-- The new mean, the selected entries, the constant term and the signed difference. -/
structure Output (I : Type*) where
  p : ℝ
  h : Bool → I → ℝ
  M : I → ℝ
  A : ℝ

noncomputable def State.input (v : State K I) : Input I where
  p := v.mean
  H := v.h 0
  T b := v.h e (b+bit)
  M := v.E
  A b := (∑ i, bitSign ℓ i * (v.h i b - v.h i (b+bit))) / (2*s)

noncomputable def State.output (v : State K I) : Output I where
  p := v.mean
  h a b := v.h (if a then e else 0) b
  M := v.E
  A := contrast bit ℓ s v

variable (z : Input I) (y : TestIndex I → ℝ)

/-- The first row uses the two means on the half containing 0. -/
def Input.first (b : I) :=
  z.p + y (.inl (false,false,0)) + y (.inl (true,false,0)) + z.H b + z.T b

noncomputable def dataPart : DataSpace K I :=
  mainData ℓ C.B C.phase C.ξ s (z.first y)
    (fun t => z.p + y (.inl (false,false,t))) (fun t => y (.inl (true,false,t)))
    (fun t => y (.inl (false,true,t))) (fun t => y (.inl (true,true,t)))

noncomputable def columnPart : ArraySpace K I :=
  mainColumn hK d F g ℓ e s (z.first y) z.M z.H z.T

/-- The signed test uses the remainder of the column divided by `s`. -/
noncomputable def signedPart (h : ArraySpace K I) (b : I) :=
  ∑ i, bitSign ℓ i * h b i

/-- The leading coordinates only need two entries and one signed sum from each channel. -/
noncomputable def readOutput (h : ArraySpace K I) : Output I where
  p := -(∑ b, z.first y b) / l
  h a b := s * h b (if a then e else 0) + y (.inr (.inl (a,b)))
  M := z.A
  A := ((signedPart ℓ h 0 + y (.inr (.inr 0))) -
    (signedPart ℓ h bit + y (.inr (.inr bit)))) / 2

variable {Z : Type*} [NormedAddCommGroup Z] (main : Z → Z)
    (decode : Z → Input I) (encode : Output I → Z)

/-- The concrete update on the leading coordinates, tests and arrays. -/
noncomputable def system : Update Z (TestIndex I → ℝ) (DataSpace K I) (ArraySpace K I) where
  main := main
  next w := encode (readOutput ℓ e bit s (decode w.1) w.2
    (columnPart hK d F g ℓ e s (decode w.1) w.2))
  Y := tests hK d F g ℓ e bit C.χ s
  Φ w := dataPart ℓ s C (decode w.1) w.2
  L := transfer ℓ e bit C.B C.phase
  Γ w := columnPart hK d F g ℓ e s (decode w.1) w.2
  G := remainder hK d F g ℓ e bit

local notation "Y" => tests hK d F g ℓ e bit C.χ s

lemma test_values (hs : 0 < s) (v : State K I) (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (t : ZMod 2) :
    let u := Y (v.data s)
    v.mean + u (.inl (false,false,t)) = half ℓ (fun _ => 1) v.p t ∧
    u (.inl (true,false,t)) = half ℓ (fun _ => 1) v.q t ∧
    u (.inl (false,true,t)) = half ℓ C.χ v.p t ∧
    u (.inl (true,true,t)) = half ℓ C.χ v.q t := by
  simp [tests, halfTest, State.data, unpack_coord s hs _ hp, unpack_coord s hs _ hq,
    mean_halves ℓ v]

lemma first_value (hs : 0 < s) (v : State K I) (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0) :
    (v.input ℓ e bit s).first (Y (v.data s)) = firstRow ℓ e bit v := by
  funext b
  obtain ⟨p,q,_⟩ := test_values hK d F g ℓ e bit s C hs v hp hq 0
  exact congrArg (fun x => x + v.h 0 b + v.h e (b+bit)) (congrArg₂ (· + ·) p q)

lemma data_value (hs : 0 < s) (v : State K I) (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0) :
    dataPart ℓ s C (v.input ℓ e bit s) (Y (v.data s)) =
      mainData ℓ C.B C.phase C.ξ s (firstRow ℓ e bit v) (half ℓ (fun _ => 1) v.p)
        (half ℓ (fun _ => 1) v.q) (half ℓ C.χ v.p) (half ℓ C.χ v.q) := by
  have h := test_values hK d F g ℓ e bit s C hs v hp hq
  unfold dataPart
  rw [first_value hK d F g ℓ e bit s C hs v hp hq]
  have p := funext (fun t => (h t).1)
  have q := funext (fun t => (h t).2.1)
  have a := funext (fun t => (h t).2.2.1)
  have b := funext (fun t => (h t).2.2.2)
  simp only [State.input]
  rw [p,q,a,b]

lemma signedPart_add (u v : ArraySpace K I) (b : I) :
    signedPart ℓ (u+v) b = signedPart ℓ u b + signedPart ℓ v b := by
  simp [signedPart, mul_add, sum_add_distrib]

lemma output_value (hs : 0 < s) (v w : State K I)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (h : ArraySpace K I)
    (hh : arrayCoord s w.h = h + remainder hK d F g ℓ e bit (v.data s))
    (hm : w.mean = -(∑ b, firstRow ℓ e bit v b) / l)
    (ha : w.E = (v.input ℓ e bit s).A) :
    readOutput ℓ e bit s (v.input ℓ e bit s) (Y (v.data s)) h = w.output ℓ e bit s := by
  let u := remainder hK d F g ℓ e bit (v.data s)
  have pt (i : K) (b : I) : s * h b i + s * u b i = w.h i b := by
    rw [← mul_add]
    change s * (h+u) b i = _
    rw [show h+u = arrayCoord s w.h from hh.symm]
    simp [arrayCoord, mul_div_cancel₀ _ hs.ne']
  have sig (b : I) : signedPart ℓ h b + signedPart ℓ u b =
      (∑ i, bitSign ℓ i * w.h i b) / s := by
    rw [← signedPart_add, show h+u = arrayCoord s w.h from hh.symm]
    simp [signedPart, arrayCoord, ← mul_div_assoc, ← sum_div]
  have last : ((signedPart ℓ h 0 + signedPart ℓ u 0) -
      (signedPart ℓ h bit + signedPart ℓ u bit)) / 2 = contrast bit ℓ s w := by
    rw [sig, sig]
    simp only [contrast, mul_sub, sum_sub_distrib]
    ring
  unfold readOutput State.output
  rw [first_value hK d F g ℓ e bit s C hs v hp hq, hm, ha]
  exact congrArg₂ (fun f t => Output.mk (-(∑ b, firstRow ℓ e bit v b) / l)
    f (v.input ℓ e bit s).A t)
    (funext fun a => funext fun b => pt (if a then e else 0) b) last

/-- The component equations follow from the exact recurrence for any choice of leading coordinates
that recovers the required inputs and outputs. -/
theorem system_orbit (hs : 0 < s) (hsq : s^2 = r)
    (he : ℓ e = 1) (ord : C.Ordered ℓ e bit he) (hu : C.U = tagKernel d hK F g)
    (a : K × K × I) (ha : a ≠ 0) (lead : State K I → Z)
    (din : ∀ j, decode (lead (C.state s a j)) = (C.state s a j).input ℓ e bit s)
    (out : ∀ v, encode (v.output ℓ e bit s) = lead v) :
    (system hK d F g ℓ e bit s C main decode encode).Orbit
      (fun j => lead (C.state s a j)) (fun j => (C.state s a j).data s)
      (fun j => arrayCoord s (C.state s a j).h) := by
  have hp (j : ℕ) (b : I) : (C.state s a j).p 0 b = 0 := by simp [Channels.state, enter]
  have hq (j : ℕ) (b : I) : (C.state s a j).q 0 b = 0 := by simp [Channels.state, enter]
  have hE (j : ℕ) (b : I) : (C.state s a j).E b + (C.state s a j).E (b+bit) = 0 :=
    enter_centered bit C.B C.χ C.phase C.U ord.flip s _ (C.centered a ha j) b
  have recu := C.recurrence s a ha hs ℓ e bit he ord.masks_eq ord.flip ord.shift₁ ord.shift₂
    ord.origin₁ ord.origin₂
  have col (j : ℕ) : arrayCoord s (C.state s a (j+1)).h =
      columnPart hK d F g ℓ e s ((C.state s a j).input ℓ e bit s) (Y ((C.state s a j).data s)) +
      remainder hK d F g ℓ e bit ((C.state s a j).data s) := by
    have eq := (recu j).2.1
    rw [hu] at eq
    rw [columnPart, first_value hK d F g ℓ e bit s C hs _ (hp j) (hq j)]
    exact split_column hK d F g ℓ e bit s hs hsq _ _ (hp j) (hq j) eq
      (column_mean ℓ e bit s he hs ord.flip _ (hE j) (hp j) (hq j))
  constructor
  · intro j
    simp only [system, din]
    rw [output_value hK d F g ℓ e bit s C hs _ _ (hp j) (hq j) _ (col j)
      (recu j).2.2.1 (funext (recu j).2.2.2), out]
  · intro j
    simp only [system, din]
    rw [data_value hK d F g ℓ e bit s C hs _ (hp j) (hq j)]
    exact split_data ℓ e bit C.B C.phase C.ξ s C.χ _ _ (hp _) (hq _) (recu j).1
  · intro j
    simp only [system, din]
    exact col j

end KeyAlternating.Fast
