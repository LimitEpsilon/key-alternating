import KeyAlternating.Masks

/-!
# The recurrence for the three arrays

The two row sums give the updates for `p` and `q`. The row at 0 gives the update for `h`.
Centering determines the new mean and the constant term.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K I : Type*} [AddCommGroup K] [Module (ZMod 2) K]
  [AddCommGroup I] [Module (ZMod 2) I] [Fintype K] [Fintype I] [DecidableEq K]
variable (ℓ : Module.Dual (ZMod 2) K) (e : K) (bit : I)
  (B : K → K) (χ : K → ℝ) (phase : K → I → ℝ) (U : I → K → K → ℝ)
  (v : State K I) (ξ : K → ℝ) {s : ℝ}

local notation "r" => (Fintype.card K : ℝ)
local notation "l" => (Fintype.card I : ℝ)

/-- The weighted means and the exceptional column in one row. -/
noncomputable def rowForm (w : K → ℝ) (i : K) (b : I) :=
  half ℓ w v.p (ℓ i) + ξ i * half ℓ w v.q (ℓ i) + special ℓ e bit v i b

/-- The contribution of the first row to each entry of `p`. -/
noncomputable def firstRow (b : I) :=
  half ℓ (fun _ => 1) v.p 0 + half ℓ (fun _ => 1) v.q 0 + v.h 0 b + v.h e (b+bit)

/-- The two data arrays use the same formula with different weights. -/
theorem step_pq (he : ℓ e = 1)
    (flip : ∀ (f : I → ℝ) (b : I), f b + f (b+bit) = 2 / l * ∑ c, f c)
    (hE : ∀ b, v.E b + v.E (b+bit) = 0)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (hξ : ∀ i, ξ (i+e) = ξ i) (hχ : ∀ i, χ (i+e) = χ i)
    (hξ0 : ξ 0 = 1) (hχ0 : χ 0 = 1) (hs : 0 < s) (z : K) (b : I) (hz : z ≠ 0) :
    let v' := enter B χ phase U s (ordered ℓ e bit v ξ s)
    v'.p z b = -firstRow ℓ e bit v b + rowForm ℓ e bit v ξ (fun _ => 1) (B z) b ∧
    v'.q z b = 2 * phase z b * rowForm ℓ e bit v ξ χ (B z) b := by
  have rows (i : K) : s * row (ordered ℓ e bit v ξ s) i b =
      rowForm ℓ e bit v ξ (fun _ => 1) i b := by
    simpa only [signedRow, one_mul, row, rowForm] using
      signedRow_ordered ℓ e bit he flip v hE hp hq ξ (fun _ => 1) hξ (fun _ => rfl) rfl hs i b
  have first : rowForm ℓ e bit v ξ (fun _ => 1) 0 b = firstRow ℓ e bit v b := by
    simp [rowForm, special, firstRow, hξ0, add_assoc]
  simp only [enter, hz, ite_false, mul_sub, rows, first]
  constructor
  · ring
  · rw [show 2 * s * phase z b = 2 * phase z b * s by ring, mul_assoc,
      signedRow_ordered ℓ e bit he flip v hE hp hq ξ χ hξ hχ hχ0 hs]
    rfl

/-- The sign of the selected bit. -/
noncomputable def bitSign (j : K) : ℝ := if ℓ j = 0 then 1 else -1

/-- The column before multiplication by the Walsh squares. -/
noncomputable def columnInput (s : ℝ) (b : I) (j : K) :=
  let t := b + ℓ j • bit
  v.p (dropBit ℓ e j) t + v.q (dropBit ℓ e j) t +
    s * v.E b * (if j = 0 ∨ j = e then 0 else bitSign ℓ j) +
    r * (if j = 0 then v.h 0 b else if j = e then v.h e (b+bit) else 0)

lemma column_entry (he : ℓ e = 1) (hE : ∀ b, v.E b + v.E (b+bit) = 0)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (hξ : ∀ i, ξ (i+e) = ξ i) (hξ0 : ξ 0 = 1) (hs : 0 < s) (b : I) (j : K) :
    s * r * ordered ℓ e bit v ξ s 0 j b = columnInput ℓ e bit v s b j := by
  have hr : 0 < r := by positivity
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hξe : ξ e = 1 := by simpa [hξ0] using hξ 0
  have hneg : v.E (b+bit) = -v.E b := by linarith [hE b]
  by_cases h : j = 0
  · subst j
    simp [ordered, exchange, State.read, columnInput, dropBit, hp, hq]
    field_simp
  by_cases h' : j = e
  · subst j
    simp [ordered, exchange, State.read, columnInput, dropBit, hp, hq, he, he0, two_add_self]
    field_simp
  have jne : j + e ≠ 0 := fun hj => h' (by
    rw [← add_zero j, ← two_add_self e, ← add_assoc, hj, zero_add])
  rcases (show ℓ j = 0 ∨ ℓ j = 1 from or_iff_not_imp_left.mpr ZMod2_eq_one_of_ne_zero)
    with hj | hj <;>
    simp [ordered, exchange, State.read, columnInput, bitSign, dropBit, hj, h, h', jne,
      hξ0, hξe, hneg] <;> field_simp <;> ring

/-- The exceptional column uses only the data arrays, the constant term and two entries of `h`. -/
theorem step_h (he : ℓ e = 1) (hE : ∀ b, v.E b + v.E (b+bit) = 0)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (hξ : ∀ i, ξ (i+e) = ξ i) (hξ0 : ξ 0 = 1) (hs : 0 < s) (a : K) (b : I) :
    (enter B χ phase U s (ordered ℓ e bit v ξ s)).h a b =
      ∑ j, U b a j * columnInput ℓ e bit v s b j := by
  simp only [enter, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← column_entry ℓ e bit v ξ he hE hp hq hξ hξ0 hs]
  ring

/-- The average of the two half means. -/
noncomputable def State.mean (v : State K I) := (∑ z, ∑ b, v.p z b) / (l*r)

lemma mean_halves :
    v.mean = (half ℓ (fun _ => 1) v.p 0 + half ℓ (fun _ => 1) v.p 1) / 2 := by
  have h (z : K) : ℓ z = 1 ↔ ℓ z ≠ 0 :=
    ⟨fun hz => hz.symm ▸ one_ne_zero, ZMod2_eq_one_of_ne_zero⟩
  simp only [State.mean, half, one_mul, h, ← mul_add, sum_filter_add_sum_filter_not]
  ring

/-- Summing the data update gives the mean directly since the input is centered. -/
theorem enter_mean (hB : Function.Bijective B) (hb : B 0 = 0) (s : ℝ)
    (f : K → K → I → ℝ) (hf : ∑ i, ∑ j, ∑ b, f i j b = 0) :
    (enter B χ phase U s f).mean = -(∑ b, s * row f 0 b) / l := by
  have hr : 0 < r := by positivity
  have p (z : K) (b : I) : (enter B χ phase U s f).p z b =
      s * (row f (B z) b - row f 0 b) := by
    by_cases hz : z = 0 <;> simp [enter, hz, hb]
  have total : ∑ z, ∑ b, row f (B z) b = 0 := by
    refine (Equiv.sum_comp (Equiv.ofBijective B hB) (fun z => ∑ b, row f z b)).trans ?_
    refine Eq.trans ?_ hf
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [State.mean, p, ← mul_sum, sum_sub_distrib, total, zero_sub,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- The mask order preserves the sum over all coordinates. -/
theorem ordered_total (he : ℓ e = 1) (s : ℝ) :
    ∑ i, ∑ j, ∑ b, ordered ℓ e bit v ξ s i j b =
    ∑ i, ∑ j, ∑ b, v.read ξ s i j b := by
  have h := Equiv.sum_comp (masks ℓ e bit he).toEquiv
    (fun m => v.read ξ s m.1 m.2.1 m.2.2)
  simp only [Fintype.sum_prod_type] at h
  exact h

/-- The constant terms at complementary bits cancel. -/
lemma enter_centered
    (flip : ∀ (f : I → ℝ) (b : I), f b + f (b+bit) = 2 / l * ∑ c, f c)
    (s : ℝ) (f : K → K → I → ℝ) (hf : ∑ i, ∑ j, ∑ b, f i j b = 0) (b : I) :
    (enter B χ phase U s f).E b + (enter B χ phase U s f).E (b+bit) = 0 := by
  simp only [enter, row, ← sum_add_distrib, flip, ← mul_sum, hf, mul_zero]

/-- Subtracting the two exceptional terms gives the signed difference of the two columns. -/
lemma special_sub (he : ℓ e = 1) (b : I) :
    ∑ i, (special ℓ e bit v i b - special ℓ e bit v i (b+bit)) =
      ∑ i, bitSign ℓ i * (v.h i b - v.h i (b+bit)) := by
  rw [pair_sum ℓ e he 0, pair_sum ℓ e he 0
    (fun i => bitSign ℓ i * (v.h i b - v.h i (b+bit)))]
  apply sum_congr rfl
  intro z hz
  have h0 : ℓ z = 0 := (mem_filter.mp hz).2.trans (map_zero _)
  simp [special, bitSign, dropBit, h0, he, add_assoc, two_add_self]
  ring

/-- The new constant term is the signed difference of the two columns divided by `2*s`.
With only one bit value the difference is 0. -/
theorem step_E (he : ℓ e = 1)
    (flip : ∀ (f : I → ℝ) (b : I), f b + f (b+bit) = 2 / l * ∑ c, f c)
    (hE : ∀ b, v.E b + v.E (b+bit) = 0)
    (hp : ∀ b, v.p 0 b = 0) (hq : ∀ b, v.q 0 b = 0)
    (hξ : ∀ i, ξ (i+e) = ξ i) (hs : 0 < s)
    (hf : ∑ i, ∑ j, ∑ b, v.read ξ s i j b = 0) (b : I) :
    (enter B χ phase U s (ordered ℓ e bit v ξ s)).E b =
      (∑ i, bitSign ℓ i * (v.h i b - v.h i (b+bit))) / (2*s) := by
  have cancel := enter_centered bit B χ phase U flip s _ ((ordered_total ℓ e bit v ξ he s).trans hf) b
  have rows (i : K) (c : I) : s * row (ordered ℓ e bit v ξ s) i c =
      rowForm ℓ e bit v ξ (fun _ => 1) i c := by
    simpa only [signedRow, one_mul, row, rowForm] using
      signedRow_ordered ℓ e bit he flip v hE hp hq ξ (fun _ => 1) hξ (fun _ => rfl) rfl hs i c
  rw [← special_sub ℓ e bit v he, eq_div_iff (by positivity)]
  simp only [enter] at cancel ⊢
  rw [show (∑ i, row (ordered ℓ e bit v ξ s) i b) * (2*s) =
      s * (∑ i, row (ordered ℓ e bit v ξ s) i b) -
      s * (∑ i, row (ordered ℓ e bit v ξ s) i (b+bit)) by linear_combination s * cancel]
  simp only [mul_sum, ← sum_sub_distrib, rows, rowForm, add_sub_add_left_eq_sub]

end KeyAlternating.Fast
