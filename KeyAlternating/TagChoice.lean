import KeyAlternating.Trajectory

/-!
# The repeated tag and the bit

The correlation bound gives a nonzero tag in the required half of the field.
The same half contains the difference of its image and the image of 0.
-/

open Module Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

local notation "𝔽" => ZMod 2
variable {I : Type*} [AddCommGroup I] [Module 𝔽 I] [Fintype I] [DecidableEq I]

/-- For either bit size, there is a shift that averages the two entries.
The pairing of the bit with its masks is symmetric. -/
theorem bit_choice (hl : Fintype.card I ≤ 2) (d : I ≃+ Dual 𝔽 I) :
    (∀ i x, d i x = d x i) ∧
    ∃ bit : I, ∀ (f : I → ℝ) b,
      f b + f (b+bit) = 2 / (Fintype.card I : ℝ) * ∑ c, f c := by
  by_cases h : Fintype.card I ≤ 1
  · have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp h
    have : Unique I := uniqueOfSubsingleton 0
    refine ⟨fun i x => by rw [Subsingleton.elim i x], 0, fun f b => ?_⟩
    simp [Subsingleton.elim b default]
    ring
  have h2 : Fintype.card I = 2 := by omega
  have pair (x y : I) (hxy : x ≠ y) : ({x,y} : Finset I) = univ := by
    apply eq_univ_of_card
    simp [hxy,h2]
  constructor
  · intro i x
    by_cases hi : i = 0
    · simp [hi]
    have hx : x = i ∨ x = 0 := by
      simpa using (show x ∈ ({i,0} : Finset I) by rw [pair i 0 hi]; exact mem_univ _)
    rcases hx with rfl | rfl <;> simp
  · have : Nontrivial I := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
    obtain ⟨bit,hbit⟩ := exists_ne (0 : I)
    refine ⟨bit, fun f b => ?_⟩
    have hb : b ≠ b + bit := by intro hh; exact hbit (add_left_cancel (hh.symm.trans (add_zero b).symm))
    rw [← pair b (b+bit) hb, sum_pair hb, h2]
    norm_num

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module 𝔽 K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

theorem trace_choice : ∃ e, traceDual hK hn e e = 1 := by
  obtain ⟨e,he⟩ := Even.exists_tr_eq_one hK hn
  refine ⟨e, ?_⟩
  simp [traceDual_apply, Gold.trForm, ← sq, Gold.tr_sq hK, he]

/-- The correlation of the two signs along the tag permutation. -/
noncomputable def tagCorrelation (ℓ : Dual 𝔽 K) (F : Equiv.Perm K) :=
  ∑ x, (chi (ℓ x) : ℝ) * chi (ℓ (F x))

/-- If the two signs have small correlation, the intersection contains more than the origin. -/
theorem choose_tag (ℓ : Dual 𝔽 K) {e : K} (he : ℓ e = 1) (F : Equiv.Perm K)
    (hc : |tagCorrelation ℓ F| < r - 4) : ∃ a, a ≠ 0 ∧ ℓ a = 0 ∧ ℓ (F 0 + F a) = 0 := by
  let X := fun x => (chi (ℓ x) : ℝ)
  have hnz : ℓ ≠ 0 := by intro h; simp [h] at he
  have hx : ∑ x, X x = 0 := by simp [X, ← Int.cast_sum, sum_chi, hnz]
  have hy : ∑ x, X (F x) = 0 := (Equiv.sum_comp F X).trans hx
  have hz : |X (F 0)| = 1 := by unfold X chi; split_ifs <;> norm_num
  have large : 4 < ∑ x, (1 + X x) * (1 + X (F 0) * X (F x)) := by
    have t (x : K) : (1 + X x) * (1 + X (F 0) * X (F x)) =
        1 + X x + X (F 0) * X (F x) + X (F 0) * (X x * X (F x)) := by ring
    simp only [t, sum_add_distrib, ← mul_sum, hx, hy, sum_const, card_univ, nsmul_eq_mul,
      mul_one, mul_zero, add_zero]
    have q : |X (F 0) * tagCorrelation ℓ F| < r - 4 := by rw [abs_mul, hz, one_mul]; exact hc
    change 4 < r + X (F 0) * tagCorrelation ℓ F
    linarith [(abs_lt.mp q).1]
  by_contra! h
  have zero (x : K) (hxn : x ≠ 0) :
      (1 + X x) * (1 + X (F 0) * X (F x)) = 0 := by
    by_cases h₁ : ℓ x = 0
    · have h₂ := h x hxn h₁
      have eq : X (F 0) * X (F x) = -1 := by
        unfold X
        rw [← Int.cast_mul, ← chi_add, ← map_add]
        simp only [chi, ite_eq_right h₂]; norm_num
      rw [eq]
      ring
    · simp [X, chi, h₁]
  rw [sum_eq_single 0 (fun x _ hxn => zero x hxn) (by simp)] at large
  have h₀ : X 0 = 1 := by simp [X, chi]
  rw [h₀, ← sq, ← sq_abs (X (F 0)), hz] at large
  norm_num at large

/-- Adding `e` preserves the signs used in the two row sums. -/
theorem sign_invariant {e t : K} (ht : traceDual hK hn e t = 0) (x : K) :
    Even.psi hK ((x+e)*t) = Even.psi hK (x*t) := by
  rw [add_mul, Even.psi_add]
  change _ * chi (traceDual hK hn e t) = _
  rw [ht, show chi 0 = 1 by rfl, mul_one]

/-- The sign and mask conditions for the recurrence. -/
structure Channels.Ordered (C : Channels K I) (ℓ : Dual 𝔽 K) (e : K) (bit : I)
    (he : ℓ e = 1) : Prop where
  masks_eq : C.S = masks ℓ e bit he
  flip : ∀ (f : I → ℝ) (b : I), f b + f (b+bit) = 2 / (Fintype.card I : ℝ) * ∑ c, f c
  shift₁ : ∀ i, C.ξ (i+e) = C.ξ i
  shift₂ : ∀ i, C.χ (i+e) = C.χ i
  origin₁ : C.ξ 0 = 1
  origin₂ : C.χ 0 = 1

/-- The repeated tag and the bit shift work for every choice of the data map and offset. -/
theorem choose_order (F : Equiv.Perm K) (g : K → I) (hl : Fintype.card I ≤ 2)
    {e : K} (he : traceDual hK hn e e = 1)
    (hc : |tagCorrelation (traceDual hK hn e) F| < r - 4) :
    ∃ (a : K) (ha : a ≠ 0) (bit : I) (d : I ≃+ Dual 𝔽 I) (hd : ∀ i x, d i x = d x i),
      ∀ (B : K ≃+ K) (c : K),
        (repeatedChannels hK hn d hd F g B ha c (masks (traceDual hK hn e) e bit he)).Ordered
          (traceDual hK hn e) e bit he := by
  obtain ⟨a,ha,h₁,h₂⟩ := choose_tag _ he F hc
  let d := (Module.finBasis 𝔽 I).toDualEquiv.toAddEquiv
  obtain ⟨hd,bit,hbit⟩ := bit_choice hl d
  refine ⟨a,ha,bit,d,hd,fun B c => ⟨rfl,hbit,?_,?_,?_,?_⟩⟩
  · intro i
    exact congrArg Int.cast (sign_invariant hK hn h₂ i)
  · intro i
    change (Even.psi hK (a*(i+e)) : ℝ) = Even.psi hK (a*i)
    rw [mul_comm, mul_comm a, sign_invariant hK hn h₁]
  · change (Even.psi hK (0 * (F 0 + F a)) : ℝ) = 1
    simp [Even.psi, chi]
  · change (Even.psi hK (a * 0) : ℝ) = 1
    simp [Even.psi, chi]

end KeyAlternating.Fast
