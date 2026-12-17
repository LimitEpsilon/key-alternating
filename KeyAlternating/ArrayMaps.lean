import KeyAlternating.Parity
import KeyAlternating.LinearReturns

/-!
# Dependence of the array maps on the data word

The two inputs to the tests are additive functions of the leading coordinates and the tests.
The choice of the data map and offset acts on their outputs by the same change of coordinates.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (s : ℝ)
    {W : Type*} [Fintype W] (decode : (W → ℝ) → Input I)
    (C : Channels K I)

/-- Additivity of the entries used in the update of the two arrays. -/
structure ReadsAdd : Prop where
  mean : ∀ x y, (decode (x+y)).p = (decode x).p + (decode y).p
  H : ∀ x y b, (decode (x+y)).H b = (decode x).H b + (decode y).H b
  T : ∀ x y b, (decode (x+y)).T b = (decode x).T b + (decode y).T b
  M : ∀ x y b, (decode (x+y)).M b = (decode x).M b + (decode y).M b

lemma even_add : ReadsAdd (I := I) evenInput := by
  constructor <;> intros <;> simp [evenInput]

lemma odd_add : ReadsAdd (I := I) oddInput := by
  constructor <;> intros <;> simp [oddInput] <;> split_ifs <;> ring

lemma ReadsAdd.first (h : ReadsAdd decode) (x y : W → ℝ) (u v : TestIndex I → ℝ) (b : I) :
    (decode (x+y)).first (u+v) b = (decode x).first u b + (decode y).first v b := by
  simp only [Input.first, h.mean, h.H, h.T, Pi.add_apply]
  ring

lemma dataPart_add (h : ReadsAdd decode) (x y : W → ℝ) (u v : TestIndex I → ℝ) :
    dataPart ℓ s C (decode (x+y)) (u+v) =
      dataPart ℓ s C (decode x) u + dataPart ℓ s C (decode y) v := by
  ext b i <;> by_cases hi : i = 0 <;>
    simp [dataPart, mainData, arrayCoord, hi, h.first, h.mean] <;> ring

lemma columnPart_add (h : ReadsAdd decode) (x y : W → ℝ) (u v : TestIndex I → ℝ) :
    columnPart hK d F g ℓ e s (decode (x+y)) (u+v) =
      columnPart hK d F g ℓ e s (decode x) u + columnPart hK d F g ℓ e s (decode y) v := by
  have p (b : I) (j : K) :
      peaks ℓ e s (decode (x+y)).M (decode (x+y)).H (decode (x+y)).T b j =
      peaks ℓ e s (decode x).M (decode x).H (decode x).T b j +
      peaks ℓ e s (decode y).M (decode y).H (decode y).T b j := by
    simp only [peaks, h.H, h.T, h.M]
    split_ifs <;> ring
  ext b i
  simp only [columnPart, mainColumn, WithLp.ofLp_toLp, Pi.add_apply, PiLp.add_apply,
    residual, p, mul_add, sum_add_distrib, add_div, h.first]
  split_ifs <;> ring

/-- Two choices of parameters differ only by a permutation and a sign on the second array. -/
structure Moved (C' : Channels K I) (k : K) (B : K ≃+ K) : Prop where
  origin : ∀ z, C.B z = z
  perm : C'.B = B
  same₁ : C'.χ = C.χ
  same₂ : C'.ξ = C.ξ
  phase : ∀ z b, C'.phase z b = C.phase (B z) b * Even.psi hK (B z*k)

variable {C' : Channels K I} {k : K} {B : K ≃+ K}

lemma dataPart_move (h : Moved hK C C' k B) (z : Input I) (y : TestIndex I → ℝ) :
    dataPart ℓ s C' z y = move hK k B (dataPart ℓ s C z y) := by
  ext b i <;> by_cases hi : i = 0 <;>
    simp [dataPart, mainData, arrayCoord, move, hi, h.perm, h.origin, h.same₂, h.phase]; ring

lemma transfer_move (h : Moved hK C C' k B) (x : ArraySpace K I) :
    transfer ℓ e bit C'.B C'.phase x = move hK k B (transfer ℓ e bit C.B C.phase x) := by
  ext b i <;> by_cases hi : i = 0 <;>
    simp [shiftColumn, transfer, move, h.perm, h.origin, h.phase, hi]; split_ifs <;> ring

variable (main : (W → ℝ) → (W → ℝ)) (encode : Output I → W → ℝ)

local notation "U" => system hK d F g ℓ e bit s C main decode encode

/-- The other row and column bounds follow from the component estimates.
Only the action of the tests on constant arrays needs a separate bound. -/
theorem select_system [DecidableEq W] (hn : 2 ≤ n)
    (hs : 0 < s) (hsq : s^2 = (Fintype.card K : ℝ)) (h : ReadsAdd decode)
    (P : K → (K ≃+ K) → Channels K I) (rel : ∀ k B, Moved hK C (P k B) k B)
    {A D : ℝ} (base : (U).Components A (1/s))
    (means : ∀ b, ‖(U).Y (insertWord false b (fun z => if z = 0 then 0 else 1))‖ ≤ A^2)
    (hd : returnConstant W (TestIndex I) I ((A^2)^2) ≤ D)
    (large : ∀ k B, (system hK d F g ℓ e bit s (P k B) main decode encode).Components D (1/s)) :
    ∃ k B, UsesDataMap B ∧
      (system hK d F g ℓ e bit s (P k B) main decode encode).Bounds D (1/s) := by
  have ha := base.large
  have hA : A ≤ A^2 := by nlinarith
  let H : Bool → ((W → ℝ) × (TestIndex I → ℝ) →+ DataSpace K I) := fun t =>
    if t then
      AddMonoidHom.mk' (fun w => (U).L ((U).Γ w)) (fun w v => by
        simp only [system, Prod.fst_add, Prod.snd_add, columnPart_add hK d F g ℓ e s decode h,
          map_add])
    else AddMonoidHom.mk' (U).Φ (fun w v =>
      dataPart_add ℓ s decode C h w.1 v.1 w.2 v.2)
  have Yb (x : DataSpace K I) : ‖(U).Y x‖ ≤ A^2 * ‖x‖ :=
    (base.test x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have Hb (t : Bool) (w : (W → ℝ) × (TestIndex I → ℝ)) : ‖H t w‖ ≤ A^2 * ‖w‖ := by
    cases t
    · exact (base.data w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    · exact (base.transfer _).trans ((mul_le_mul_of_nonneg_left (base.column w)
        (by positivity : 0 ≤ A)).trans (le_of_eq (by ring)))
  obtain ⟨k₀,B₀,hB,p⟩ := choose_linear hK (U).Y H hn hs hsq Yb Hb means
  have m := rel k₀ B₀
  refine ⟨k₀,B₀,hB,large k₀ B₀,fun w => ?_,fun w => ?_⟩
  · simp only [system, m.same₁, dataPart_move hK ℓ s C m]
    exact (p false w).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  · simp only [system, m.same₁, transfer_move hK ℓ e bit C m]
    exact (p true w).trans (mul_le_mul_of_nonneg_right hd (by positivity))

end KeyAlternating.Fast
