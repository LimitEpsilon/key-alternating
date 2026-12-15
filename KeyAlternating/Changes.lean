import KeyAlternating.SignedInverse

/-!
# Changes to the tags and signs

Changing a small number of sites has a small effect on the signed difference table.
A bound on the absolute row sums also applies to the columns by inversion.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (F G : Equiv.Perm K) (τ σ : K → ℝ)
local notation "E" => (univ.erase (0 : K))

/-- Inverting a signed permutation transposes its signed difference table. -/
lemma signed_transpose (i j : K) :
    signedCount F τ i j = signedCount F.symm (τ ∘ F.symm) j i := by
  simp only [signedCount, sum_filter]
  rw [← Equiv.sum_comp F (fun x => if F.symm (x+j) - F.symm x = i then
    (τ ∘ F.symm) x * (τ ∘ F.symm) (x+j) else 0)]
  apply sum_congr rfl
  intro x _
  have h : F (x+i) - F x = j ↔ F.symm (F x+j) - x = i := by
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, Equiv.symm_apply_eq, add_comm j, add_comm i, eq_comm]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, h]
  split_ifs with he
  · rw [sub_eq_iff_eq_add.mp he, add_comm]
  · rfl

/-- For each input difference only the changed sites and their translates can affect the count. -/
lemma change_row (S : Finset K) (hτ : ∀ x, |τ x| = 1) (hσ : ∀ x, |σ x| = 1)
    (same : ∀ x, x ∉ S → F x = G x ∧ τ x = σ x) (i : K) :
    ∑ j, |signedCount F τ i j - signedCount G σ i j| ≤ 4 * (#S : ℝ) := by
  let term := fun (P : Equiv.Perm K) (t : K → ℝ) (x j : K) =>
    if P (x+i) - P x = j then t x * t (x+i) else 0
  let w := fun x => if x ∈ S then (2:ℝ) else 0
  have one (P : Equiv.Perm K) (t : K → ℝ) (ht : ∀ x, |t x| = 1) (x : K) :
      ∑ j, |term P t x j| = 1 := by
    simp only [term, apply_ite abs, abs_zero, sum_ite_eq, mem_univ, ite_true, abs_mul, ht, one_mul]
  have entry (x : K) : ∑ j, |term F τ x j - term G σ x j| ≤ w x + w (x+i) := by
    have h := sum_le_sum (s := univ) (fun j _ => abs_sub (term F τ x j) (term G σ x j))
    rw [sum_add_distrib, one F τ hτ, one G σ hσ] at h
    by_cases hx : x ∈ S
    · exact h.trans (by unfold w; split_ifs <;> norm_num)
    by_cases hy : x+i ∈ S
    · exact h.trans (by norm_num [w,hx,hy])
    obtain ⟨f,g⟩ := same x hx
    obtain ⟨k,m⟩ := same _ hy
    simp [term, f,g,k,m,w,hx,hy]
  have t : ∑ x, w x = (#S : ℝ) * 2 := by
    simp [w]
  simp only [signedCount, sum_filter, ← sum_sub_distrib]
  refine (sum_le_sum (s := univ) fun j _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun x _ => entry x)).trans ?_
  rw [sum_add_distrib, show ∑ x, w (x+i) = ∑ x, w x from Equiv.sum_comp (Equiv.addRight i) w, t]
  exact le_of_eq (by ring)

lemma change_col (S : Finset K) (hτ : ∀ x, |τ x| = 1) (hσ : ∀ x, |σ x| = 1)
    (same : ∀ x, x ∉ S → F x = G x ∧ τ x = σ x) (j : K) :
    ∑ i, |signedCount F τ i j - signedCount G σ i j| ≤ 4 * (#S : ℝ) := by
  simp only [signed_transpose F τ, signed_transpose G σ]
  have h : ∀ x, x ∉ S.map F.toEmbedding →
      F.symm x = G.symm x ∧ (τ ∘ F.symm) x = (σ ∘ G.symm) x := by
    intro x hx
    have he : F.symm x ∉ S := fun y => hx (mem_map.mpr ⟨F.symm x,y,F.apply_symm_apply _⟩)
    obtain ⟨hh,ht⟩ := same _ he
    rw [F.apply_symm_apply] at hh
    have e : G.symm x = F.symm x := G.symm_apply_eq.mpr hh
    simp [e, ht]
  simpa only [card_map] using change_row F.symm G.symm (τ ∘ F.symm) (σ ∘ G.symm) _ (fun _ => hτ _) (fun _ => hσ _) h j

/-- Bounds on the absolute row and column sums control the squared norm. -/
theorem schur (A : K → K → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (row : ∀ i, ∑ j, |A i j| ≤ c) (col : ∀ j, ∑ i, |A i j| ≤ c) (f : K → ℝ) :
    ∑ j ∈ E, (∑ i ∈ E, f i * A i j)^2 ≤ c^2 * ∑ i ∈ E, f i^2 := by
  have point (j : K) :
      (∑ i ∈ E, f i * A i j)^2 ≤ c * ∑ i ∈ E, f i^2 * |A i j| := by
    have h := sum_mul_sq_le_sq_mul_sq E (fun i => Real.sqrt |A i j|)
      (fun i => |f i| * Real.sqrt |A i j|)
    have eq (i : K) : Real.sqrt |A i j| * (|f i| * Real.sqrt |A i j|) = |f i * A i j| := by
      rw [mul_left_comm, ← sq, Real.sq_sqrt (abs_nonneg _), abs_mul]
    simp only [eq, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at h
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans (col j)) (by positivity)
  refine (sum_le_sum (fun j _ => point j)).trans ?_
  rw [← mul_sum, sum_comm, sq c, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, mul_comm c]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans (row i)) (sq_nonneg _)

/-- A change at `m` sites adds at most `4*m` to the operator norm of the signed counts. -/
theorem change_energy (S : Finset K) (hτ : ∀ x, |τ x| = 1) (hσ : ∀ x, |σ x| = 1)
    (same : ∀ x, x ∉ S → F x = G x ∧ τ x = σ x) (c : ℝ)
    (f : K → ℝ) {D : ℝ}
    (hg : ∑ j ∈ E, (∑ i ∈ E, f i * (signedCount G σ i j - c))^2 ≤
      D * ∑ i ∈ E, f i^2) :
    ∑ j ∈ E, (∑ i ∈ E, f i * (signedCount F τ i j - c))^2 ≤
      (2*D + 32*(#S : ℝ)^2) * ∑ i ∈ E, f i^2 := by
  let A := fun i j => signedCount F τ i j - signedCount G σ i j
  have hh := schur A (by positivity : 0 ≤ 4 * (#S : ℝ))
    (change_row F G τ σ S hτ hσ same) (change_col F G τ σ S hτ hσ same) f
  have p (j : K) : (∑ i ∈ E, f i * (signedCount F τ i j - c))^2 ≤
      2 * ((∑ i ∈ E, f i * A i j)^2 + (∑ i ∈ E, f i * (signedCount G σ i j - c))^2) := by
    have eq : ∑ i ∈ E, f i * (signedCount F τ i j - c) =
        (∑ i ∈ E, f i * A i j) + (∑ i ∈ E, f i * (signedCount G σ i j - c)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold A; ring
    rw [eq]
    nlinarith [sq_nonneg ((∑ i ∈ E, f i * A i j) - (∑ i ∈ E, f i * (signedCount G σ i j - c)))]
  refine (sum_le_sum fun j _ => p j).trans ?_
  rw [← mul_sum, sum_add_distrib]
  linarith

end KeyAlternating.Fast
