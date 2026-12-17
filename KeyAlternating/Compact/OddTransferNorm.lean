import KeyAlternating.Compact.OddTransferTargets

/-!
# A linear character times a cubic sign

A linear factor multiplies each difference row by a sign. This keeps the
energy estimate of the cubic unchanged. The bounds below use that estimate
in the two places where the data and the exceptional column are separated.
-/

open Finset Module

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    {I : Type*} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I] [DecidableEq I]
    (d : I ≃+ Dual (ZMod 2) I) (F : Equiv.Perm K) (g : K → I)
    (ℓ : Dual (ZMod 2) K) (e : K) (bit : I)
local notation "r" => (Fintype.card K : ℝ)

local notation "E" => (univ.erase (0 : K))

include hn in
private lemma linear_energy {γ : K} (hγ : γ ≠ 0) (u : K) (w : K → ℝ) :
    ∑ j ∈ E, (∑ i ∈ E, w i * signedCount (Even.invPerm K)
      (fun x => (Even.psi hK (u*x) : ℝ) * cubic hK γ x) i j)^2 ≤
      30*r * ∑ i ∈ E, w i^2 := by
  let χ := fun i => (Even.psi hK (u*i) : ℝ)
  have sqχ (x : K) : χ x ^ 2 = 1 := by
    unfold χ Even.psi chi
    split_ifs <;> norm_num
  have eq (i j : K) :
      signedCount (Even.invPerm K) (fun x => (Even.psi hK (u*x) : ℝ) * cubic hK γ x) i j =
        χ i * signedCount (Even.invPerm K) (cubic hK γ) i j := by
    rw [signedCount, signedCount, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_add, Even.psi_add, Int.cast_mul]
    change χ x * _ * (χ x * χ i * _) = _
    linear_combination χ i * cubic hK γ x * cubic hK γ (x+i) * sqχ x
  have h := signed_energy hK hn hγ (fun i => w i * χ i)
  simp only [mul_pow, sqχ, mul_one] at h
  simp only [eq, ← mul_assoc]
  exact h

include hn in
omit [Fintype I] in
/-- The centered count matrix has energy of order the word count. -/
theorem channel_energy (b : I) (S : Finset K) {a γ u : K} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (same : ∀ x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x =
      (Even.psi hK (u*x) : ℝ) * cubic hK γ x))
    (w : K → ℝ) :
    ∑ j ∈ E, (∑ i ∈ E, w i *
        (signedCount F (channelSign d g b) i j - if b = 0 then 1 else 0))^2 ≤
      (2*(30*r) + 32*(#S : ℝ)^2) * ∑ i ∈ E, w i^2 := by
  have ht (x : K) : |channelSign d g b x| = 1 := by
    unfold channelSign chi
    split_ifs <;> norm_num
  by_cases hb : b = 0
  · rw [ite_eq_left hb]
    refine change_energy F (scaledInv ha) _ (fun _ => 1) S ht (by simp) ?_ _ _
      ((scale_energy ha _ w _).trans_le (unsigned_energy hK hn w))
    intro x hx
    exact ⟨(same x hx).1, by simp [hb, channelSign, chi]⟩
  rw [ite_eq_right hb]
  refine change_energy F (scaledInv ha) _ (fun x => (Even.psi hK (u*x) : ℝ) * cubic hK γ x)
    S ht ?_ ?_ _ _ ?_
  · intro x
    unfold cubic Even.psi chi
    split_ifs <;> norm_num
  · exact fun x hx => ⟨(same x hx).1, (same x hx).2 hb⟩
  · rw [scale_energy]
    simpa only [sub_zero] using linear_energy hK hn hγ u w

include hn in
private lemma modulated_norm (b : I) (S : Finset K) {a γ u : K} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (same : ∀ x, x ∉ S → F x = a*x⁻¹ ∧ (b ≠ 0 → channelSign d g b x =
      (Even.psi hK (u*x) : ℝ) * cubic hK γ x))
    (f : K → ℝ) (hf : b = 0 → f 0 = 0) :
    ∑ i, residual hK d F g b f i ^ 2 ≤
      (1+(2*(30*r) + 32*(#S : ℝ)^2))/r^2 * ∑ i, f i^2 := by
  refine residual_energy hK hn d F g b f hf (by positivity) ?_
  exact channel_energy hK hn d F g b S ha hγ same

include hn
private lemma residual_bound {s L : ℝ} (hsq : s^2 = r) (sites : Changes hK d F g s L)
    (b : I) (f : K → ℝ) (hf : b = 0 → f 0 = 0) :
    ∑ i, residual hK d F g b f i ^ 2 ≤ (61+32*L^2)*r/r^2 * ∑ i, f i^2 := by
  obtain ⟨S,a,γ,u,ha,hγ,hS,same⟩ := sites.sites
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := K)
  have hS' : (#S : ℝ)^2 ≤ L^2*r := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hS 2
  exact (modulated_norm hK hn d F g b S ha hγ (same b) f hf).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith)
      (by positivity)) (by positivity))

private lemma small_remainder (he : ℓ e = 1) {s L : ℝ}
    (hs : 0 < s) (hsq : s^2 = r) (sites : Changes hK d F g s L)
    (x : DataSpace K I) :
    ‖remainder hK d F g ℓ e bit x‖ ≤ Real.sqrt (8*(61+32*L^2)) * (1/s * ‖x‖) := by
  have hr' : 0 < r := by positivity
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, hsq]
  simp only [remainder, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have h₀ : b = 0 → columnData ℓ e bit x b 0 = 0 := fun _ => by simp [columnData, dropBit]
  refine (residual_bound hK hn d F g hsq sites b _ h₀).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (columnData_energy ℓ e bit he x b) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

variable (s : ℝ)

private lemma small_column (W M H T : I → ℝ) (hsq : s^2 = r) {L u : ℝ}
    (sites : Changes hK d F g s L) (hu : 0 ≤ u)
    (hh : H 0 = 0) (bound : ∀ b, |W b| ≤ u ∧ |M b| ≤ u ∧ |H b| ≤ u ∧ |T b| ≤ u) :
    ‖mainColumn hK d F g ℓ e s W M H T‖ ≤ Real.sqrt (6*(61+32*L^2)+2)*u := by
  have hr' : 0 < r := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_
  obtain ⟨hw,hm,h₀,ht⟩ := bound b
  let v := residual hK d F g b (peaks ℓ e s M H T b)
  have hz : b = 0 → peaks ℓ e s M H T b 0 = 0 := fun hb => by simp [peaks,hb,hh]
  have vn : ∑ i, v i^2 ≤ 3*(61+32*L^2)*u^2 := by
    refine (residual_bound hK hn d F g hsq sites b _ hz).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (peaks_energy ℓ e s M H T hsq b hm h₀ ht) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have point (i : K) : ‖mainColumn hK d F g ℓ e s W M H T b i‖^2 ≤
      2*(v i ^ 2 + u^2/r) := by
    simp only [mainColumn, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    change (v i + _)^2 ≤ _
    split_ifs
    · nlinarith [show 0 ≤ u^2/r by positivity]
    · have h : (W b/s)^2 ≤ u^2/r := by
        rw [div_pow, hsq]
        exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hw.trans (le_abs_self u))) hr'.le
      nlinarith [sq_nonneg (v i - W b/s)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  refine (sum_le_sum fun i _ => point i).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hr'.ne']
  linarith

variable (C : Channels K I)
local notation "U" => system hK d F g ℓ e bit s C leading oddInput (oddOutput bit)

omit hn in
private lemma leading_lipschitz (x y : Fin 6 → ℝ) : ‖leading x - leading y‖ ≤ 4*‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  by_cases hi : i = 4
  · have h (j : Fin 6) : -‖x-y‖ ≤ x j - y j ∧ x j - y j ≤ ‖x-y‖ :=
      abs_le.mp (norm_le_pi_norm (x-y) j)
    rw [hi, Pi.sub_apply, Real.norm_eq_abs, leading, leading, Function.update_self,
      Function.update_self, abs_le]
    constructor <;> linarith only [h 1,h 2,h 3,h 5]
  simp only [Pi.sub_apply, leading, Function.update_of_ne hi]
  exact (norm_le_pi_norm (oddMap x - oddMap y) i).trans (leading_lipschitz_odd _ _)

/-- The recurrence has uniformly bounded components when the leading error is small. -/
theorem components (he : ℓ e = 1) (hs : 1 ≤ s) (hsq : s^2 = r)
    {L B D : ℝ} (sites : Changes hK d F g s L) (hb : 0 ≤ B) (hd : componentConstant L B ≤ D)
    (perturb : ∀ w, ‖(U).next w - leading w.1‖ ≤ B * (1/s * ‖w‖ + ‖w.2‖)) :
    (U).Components D (1/s) := by
  have h := odd_reads (I := I)
  have h0 : leading 0 = 0 := by
    funext i
    fin_cases i <;> norm_num [leading, oddMap, Function.update_apply]
  have hs' : 0 < s := by linarith
  have hδ : 1/s ≤ 1 := by rw [div_le_iff₀ hs']; simpa
  have h₁ := Real.sqrt_nonneg (8*(61+32*L^2))
  have h₂ := Real.sqrt_nonneg (6*(61+32*L^2)+2)
  unfold componentConstant at hd
  have hD : 20 ≤ D := by linarith
  have small (x : DataSpace K I) : ‖remainder hK d F g ℓ e bit x‖ ≤ D*(1/s*‖x‖) :=
    (small_remainder hK hn d F g ℓ e bit he hs' hsq sites x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have phase := fun i b => (C.signs i b).2.2
  refine ⟨by linarith, by positivity, hδ, fun x y => (leading_lipschitz x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), ?_, ?_,
    tests_bound hK d F g ℓ e bit C.χ s hs' hsq (fun i => (C.signs i 0).1) (by linarith) small,
    ?_, fun a => (transfer_bound ℓ e bit C.B C.phase phase a).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), ?_, small⟩
  · intro w
    have hz : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hy : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have ml : ‖leading w.1‖ ≤ 4*‖w.1‖ := by simpa [h0] using leading_lipschitz w.1 0
    have b := (perturb w).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg w) hδ) hy) hb)
    refine (norm_le_norm_sub_add _ (leading w.1)).trans ((add_le_add b ml).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right (show 2*B+4 ≤ D by linarith) (norm_nonneg w)]
  · intro w
    exact (perturb w).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro w
    have hz : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have y (i : TestIndex I) : |w.2 i| ≤ ‖w‖ :=
      (norm_le_pi_norm w.2 i).trans (by rw [Prod.norm_def]; exact le_max_right _ _)
    have y' (i : TestIndex I) : |w.2 i| ≤ 5*‖w‖ := (y i).trans (by linarith [norm_nonneg w])
    have hξ (i : K) : |C.ξ i| ≤ 1 :=
      le_of_sq_le_sq (by rw [sq_abs, (C.signs i 0).2.1, one_pow]) zero_le_one
    refine (mainData_bound ℓ C.B C.phase C.ξ s _ _ _ _ _ hsq phase hξ (by positivity)
      (first_bound oddInput h w) ?_).trans ?_
    · intro t
      refine ⟨?_, y' _, y' _, y' _⟩
      exact (abs_add_le _ _).trans ((add_le_add ((h.mean _).trans hz) (y _)).trans
        (by linarith [norm_nonneg w]))
    · nlinarith [mul_le_mul_of_nonneg_right hD (norm_nonneg w)]
  · intro w
    have hz : ‖w.1‖ ≤ 5*‖w‖ := (show ‖w.1‖ ≤ ‖w‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans
      (by linarith [norm_nonneg w])
    refine (small_column hK hn d F g ℓ e s _ _ _ _ hsq sites
      (by positivity) (h.origin w.1) (fun b => ⟨first_bound oddInput h w b, (h.sign _ b).trans hz,
        (h.height _ b).trans hz, (h.other _ b).trans hz⟩)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)

end KeyAlternating.CompactOdd
