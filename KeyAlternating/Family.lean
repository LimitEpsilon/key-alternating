import KeyAlternating.TestMeans

/-!
# The family before choosing the linear map and offset

The sign targets control the tests of constant arrays.
The choice of the repeated tag and the bit order works for every member of the family.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (hd : ∀ i x, d i x = d x i)
    (F : Equiv.Perm K) (g : K → I)
    (e : K) (bit : I) {s D : ℝ}
local notation "r" => (Fintype.card K : ℝ)
local notation "ℓ" => (traceDual hK hn e)

theorem selected_even (hl : Fintype.card I = 1) (he : ℓ e = 1)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D)
    (entry : |tagAmplitude hK d F g 0 e e - s| ≤ D) :
    Selected hK d F g e bit s (4*tolerance D) := by
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hl.le
  have hb : bit = 0 := Subsingleton.elim _ _
  have hp : 1 ≤ tolerance D := by unfold tolerance; nlinarith
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  constructor
  · exact fun h => (h hb).elim
  intro b i hi hnz
  rw [Subsingleton.elim b 0] at hnz ⊢
  rcases hi with h | hi
  · exact (hnz ⟨rfl,h⟩).elim
  subst i
  rw [tag_transpose d hK F g 0 e 0, tag_origin d hK hn, ite_eq_right he0, mul_zero, abs_zero]
  exact ⟨by linarith, (kernel_entry hK d F g hs hsq hc entry).2.trans (by linarith),
    fun h => (h hb).elim⟩

theorem selected_odd (he : ℓ e = 1)
    (all : ∀ b, b = 0 ∨ b = bit)
    (hs : 1 ≤ s) (hsq : s^2 = r) (hc : 1 ≤ D) (t : OddTargets hK d F g e bit s D) :
    Selected hK d F g e bit s (4*tolerance D) := by
  have hp : 1 ≤ tolerance D := by unfold tolerance; nlinarith
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hχ : Even.psi hK (e*e) = -1 := by
    change chi (traceDual hK hn e e) = -1
    rw [he]
    decide
  have u := rows_of_targets hK hn d F g e bit hχ hs hsq hc t
  have row (x : ℝ) (h : |x-1| ≤ 3*tolerance D * (1/s)) : |x| ≤ 4*tolerance D := by
    have hs' : 1/s ≤ 1 := div_le_self (by norm_num) hs
    have v := mul_le_of_le_one_right (by positivity : 0 ≤ 3*tolerance D) hs'
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h]
  refine ⟨fun _ => t.gap, ?_⟩
  intro b i hi hnz
  rcases all b with rfl|rfl
  · rcases hi with h | hi
    · exact (hnz ⟨rfl,h⟩).elim
    subst i
    rw [tag_transpose d hK F g 0 e 0, tag_origin d hK hn, ite_eq_right he0, mul_zero, abs_zero]
    exact ⟨by linarith, row _ u.entry₀, fun _ => row _ u.row₀⟩
  · exact ⟨row _ (u.entry₁ i hi 0 (Or.inl rfl)), row _ (u.entry₁ i hi e (Or.inr rfl)),
      fun _ => row _ (u.row₁ i hi)⟩

lemma amplitude_zero :
    tagAmplitude hK d F g 0 e e = tagCorrelation ℓ F := by
  apply sum_congr rfl
  intro i _
  simp only [Even.psi_add, Int.cast_mul, map_zero, LinearMap.zero_apply,
    show chi 0 = 1 by rfl, Int.cast_one, one_mul]
  rw [mul_comm]
  rfl

variable (he : traceDual hK hn e e = 1) {a : K} (ha : a ≠ 0)

set_option maxHeartbeats 800000 in
/-- The word map and offset on the data are the adjoints prescribed by the mask order. -/
noncomputable def family (k : K) (B : K ≃+ K) : Channels K I :=
  repeatedChannels hK hn d hd F g B ha (transposeMap (traceDual hK hn) B k) (masks (traceDual hK hn e) e bit he)

local notation "P" => family hK hn d hd F g e bit he ha

lemma family_move (k : K) (B : K ≃+ K) :
    Moved hK (P 0 (AddEquiv.refl K)) (P k B) k B := by
  refine ⟨fun _ => rfl, rfl, rfl, rfl, fun z b => ?_⟩
  change tagPhase d hK g (transposeMap (traceDual hK hn) B k) a z b =
    tagPhase d hK g (transposeMap (traceDual hK hn) (AddEquiv.refl K) 0) a (B z) b *
      Even.psi hK (B z*k)
  simp [tagPhase, adjoint_psi hK hn, show Even.psi hK 0 = 1 by simp [Even.psi,chi]]

lemma family_order (h₁ : ℓ a = 0) (h₂ : ℓ (F 0 + F a) = 0)
    (flip : ∀ (f : I → ℝ) b, f b + f (b+bit) = 2 / (Fintype.card I : ℝ) * ∑ c, f c)
    (k : K) (B : K ≃+ K) :
    (P k B).Ordered ℓ e bit he := by
  refine ⟨rfl, flip, fun i => congrArg Int.cast (sign_invariant hK hn h₂ i), ?_, ?_, ?_⟩
  · intro i
    change (Even.psi hK (a*(i+e)) : ℝ) = Even.psi hK (a*i)
    rw [mul_comm, mul_comm a, sign_invariant hK hn h₁]
  · change (Even.psi hK (0 * (F 0 + F a)) : ℝ) = 1
    simp [Even.psi, chi]
  · change (Even.psi hK (a * 0) : ℝ) = 1
    simp [Even.psi, chi]

lemma family_factor (k : K) (B : K ≃+ K) {c : ℝ} (h : Contracts (P k B).P c) : 1 ≤ c :=
  repeated_factor F g (transposeMap (traceDual hK hn) B) ha _ _ h

end KeyAlternating.Fast
