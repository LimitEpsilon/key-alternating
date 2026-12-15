import KeyAlternating.Remainder

/-!
# The two terms in the data update

The exceptional column contributes a shifted sum of two entries.
The other term depends only on the half means and the first row.
-/

open Finset Module
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K I : Type*} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]
    [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I) (B : K ≃+ K)
    (phase : K → I → ℝ)
local notation "r" => (Fintype.card K : ℝ)

/-- A weighted copy of the two entries from the exceptional column. -/
noncomputable def shiftColumn (h : ArraySpace K I) : ArraySpace K I :=
  fun b => WithLp.toLp 2 fun z =>
    if z ≠ 0 ∧ ℓ (B z) = 0 then phase z b * (h b (B z) + h (b+bit) (B z+e)) else 0

/-- The two copies of the exceptional column in the data update. -/
noncomputable def transfer : ArraySpace K I →+ DataSpace K I where
  toFun h := (shiftColumn ℓ e bit B (fun _ _ => 1) h,
    shiftColumn ℓ e bit B (fun z b => 2 * phase z b) h)
  map_zero' := by ext <;> simp [shiftColumn]
  map_add' := by
    intro h h'
    ext <;> simp [shiftColumn] <;> split_ifs <;> ring

lemma shift_bound (hp : ∀ z b, |phase z b| ≤ 2) (h : ArraySpace K I) :
    ‖shiftColumn ℓ e bit B phase h‖ ≤ 4 * ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => le_of_sq_le_sq ?_ (by positivity)
  have bound (c : I) (D : Equiv.Perm K) : ∑ z, h c (D z)^2 ≤ ‖h‖^2 := by
    have eq : ∑ z, h c (D z)^2 = ∑ z, h c z^2 := Equiv.sum_comp D (fun z => h c z^2)
    rw [eq]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h c) 2
  have point (z : K) : ‖shiftColumn ℓ e bit B phase h b z‖^2 ≤
      8 * (h b (B z)^2 + h (b+bit) (B z+e)^2) := by
    simp only [shiftColumn, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    split_ifs
    · rw [mul_pow]
      have ht := pow_le_pow_left₀ (abs_nonneg _) (hp z b) 2
      rw [sq_abs] at ht
      refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
      nlinarith [sq_nonneg (h b (B z) - h (b+bit) (B z+e))]
    · simp; positivity
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_le_sum fun z _ => point z).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have right : ∑ z, h (b+bit) (B z+e)^2 ≤ ‖h‖^2 :=
    bound (b+bit) (B.toEquiv.trans (Equiv.addRight e))
  have left : ∑ z, h b (B z)^2 ≤ ‖h‖^2 := bound b B.toEquiv
  linarith

theorem transfer_bound (hp : ∀ z b, |phase z b| ≤ 1) (h : ArraySpace K I) :
    ‖transfer ℓ e bit B phase h‖ ≤ 4 * ‖h‖ := by
  rw [Prod.norm_def]
  refine max_le (shift_bound ℓ e bit B (fun _ _ => 1) (by intros; norm_num) h)
    (shift_bound ℓ e bit B (fun z b => 2 * phase z b) ?_ h)
  intro z b
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [hp z b]

variable (ξ : K → ℝ) (s : ℝ) (W : I → ℝ) (P Q A D : ZMod 2 → ℝ)

/-- The part of the data update supplied by the leading coordinates and the tests. -/
noncomputable def mainData : DataSpace K I :=
  (arrayCoord s (fun z b => if z = 0 then 0 else -W b + (P (ℓ (B z)) + ξ (B z) * Q (ℓ (B z)))),
   arrayCoord s (fun z b => if z = 0 then 0 else
      2 * phase z b * (A (ℓ (B z)) + ξ (B z) * D (ℓ (B z)))))

theorem mainData_bound (hs : s^2 = r) (hp : ∀ z b, |phase z b| ≤ 1)
    (hξ : ∀ i, |ξ i| ≤ 1) {u : ℝ} (hu : 0 ≤ u) (hw : ∀ b, |W b| ≤ u)
    (h : ∀ t, |P t| ≤ u ∧ |Q t| ≤ u ∧ |A t| ≤ u ∧ |D t| ≤ u) :
    ‖mainData ℓ B phase ξ s W P Q A D‖ ≤ 4*u := by
  rw [mainData, Prod.norm_def]
  apply max_le <;> apply array_le hs _ (by positivity) <;> intro z b <;> split_ifs
  · simpa using (show 0 ≤ 4*u by positivity)
  · obtain ⟨p,q,_⟩ := h (ℓ (B z))
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add (hw b) ((abs_add_le _ _).trans (add_le_add p ?_))).trans
      (show u+(u+u) ≤ 4*u by linarith)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hξ _)).trans q
  · simpa using (show 0 ≤ 4*u by positivity)
  · obtain ⟨_,_,q,d⟩ := h (ℓ (B z))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul (mul_le_of_le_one_right (by norm_num) (hp z b))
      ((abs_add_le _ _).trans (add_le_add q ?_)) (abs_nonneg _) (by norm_num)).trans
      (show 2*(u+u) ≤ 4*u by linarith)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hξ _)).trans d

/-- The first two equations of the recurrence split the normalized data into the two maps. -/
theorem split_data (χ : K → ℝ) (v w : State K I)
    (hp : ∀ b, w.p 0 b = 0) (hq : ∀ b, w.q 0 b = 0)
    (eq : ∀ z b, z ≠ 0 →
      w.p z b = -firstRow ℓ e bit v b + rowForm ℓ e bit v ξ (fun _ => 1) (B z) b ∧
      w.q z b = 2 * phase z b * rowForm ℓ e bit v ξ χ (B z) b) :
    w.data s =
      mainData ℓ B phase ξ s (firstRow ℓ e bit v) (half ℓ (fun _ => 1) v.p)
        (half ℓ (fun _ => 1) v.q) (half ℓ χ v.p) (half ℓ χ v.q) +
      transfer ℓ e bit B phase (arrayCoord s v.h) := by
  ext b z <;> by_cases hz : z = 0
  · simp [hz, State.data, mainData, transfer, shiftColumn, arrayCoord, hp]
  · simp [hz, State.data, mainData, transfer, shiftColumn, arrayCoord, (eq z b hz).1,
      rowForm, special]
    split_ifs <;> ring
  · simp [hz, State.data, mainData, transfer, shiftColumn, arrayCoord, hq]
  · simp [hz, State.data, mainData, transfer, shiftColumn, arrayCoord, (eq z b hz).2,
      rowForm, special]
    split_ifs <;> ring

end KeyAlternating.Fast
