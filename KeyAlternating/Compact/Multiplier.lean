import KeyAlternating.Multiplier
import KeyAlternating.DecayProfile

/-!
# Relabeling the data multipliers

The difference kernel of `repeated` only sees the multiset of multipliers and the
value on the repeated pair. In particular, inverse squares give exactly the same
difference law at every step over a finite field of characteristic two.
-/

open Finset

namespace KeyAlternating.CompactMultiplier

variable {X I : Type*} [Field X] [DecidableEq X] [AddCommGroup I]

/-- Relabel the multipliers of `repeated` by a permutation fixing zero. -/
def relabel (π : Equiv.Perm X) (h₀ : π 0 = 0) (F : Equiv.Perm X) (g : X → I)
    (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) :
    Equiv.Perm (X × X × I) :=
  let d := fun v => π (multiplier a v)
  have hn (v : X) : d v ≠ 0 := by
    rw [← h₀]
    exact π.injective.ne (multiplier_ne_zero ha v)
  let raw : Equiv.Perm (X × X × I) :=
    { toFun := fun (x, v, b) => (F v, d v * A x + (if v = 0 then c else 0), b + g v)
      invFun := fun (j, y, w) =>
        let v := F.symm j
        (A.symm ((y - (if v = 0 then c else 0)) / d v), v, w - g v)
      left_inv := by
        rintro ⟨x, v, b⟩
        simp [mul_div_cancel_left₀ _ (hn v)]
      right_inv := by
        rintro ⟨j, y, w⟩
        simp [mul_div_cancel₀ _ (hn _)] }
  raw.trans L.toEquiv

private def gap (π : Equiv.Perm X) (A : X ≃+ X) (a c w i v x : X) : X :=
  (π (multiplier a (v + i)) - π (multiplier a v)) * A x +
    (π (multiplier a (v + i)) * A w + (if v + i = 0 then c else 0) -
      (if v = 0 then c else 0))

private lemma derivative (π : Equiv.Perm X) (h₀ : π 0 = 0) (F : Equiv.Perm X)
    (g : X → I) (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (L : (X × X × I) ≃+ (X × X × I)) (x v : X) (b : I) (w i : X) (j : I) :
    relabel π h₀ F g A ha c L ((x, v, b) + (w, i, j)) - relabel π h₀ F g A ha c L (x, v, b) =
      L (F (v + i) - F v, gap π A a c w i v x, j + (g (v + i) - g v)) := by
  unfold gap
  have e (u : X × X × I) : L.toEquiv u = L u := rfl
  simp only [relabel, Equiv.trans_apply, Equiv.coe_fn_mk, e,
    ← map_sub, Prod.mk_add_mk, Prod.mk_sub_mk, map_add, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, true_and]
  constructor
  · ring
  · abel

/-- For distinct tags, a collision forces both multipliers to be one. -/
private lemma collision {a v i : X} (ha : a ≠ 0) (hi : i ≠ 0)
    (h : multiplier a (v + i) = multiplier a v) : multiplier a v = 1 := by
  by_cases hv : v = 0
  · simp [multiplier, hv]
  by_cases hu : v + i = 0
  · rw [← h]
    simp [multiplier, hu]
  simp only [multiplier, ite_eq_right hv, ite_eq_right hu, div_left_inj₀ ha] at h
  exact (hi (add_left_cancel (h.trans (add_zero v).symm))).elim

variable [Fintype X]

/-- With equal tags, the relabeling just permutes the summands. -/
private lemma sum_multiplier (π : Equiv.Perm X) (h₀ : π 0 = 0) (h₁ : π 1 = 1)
    {a : X} (ha : a ≠ 0) (f : X → ℝ) :
    ∑ v, f (π (multiplier a v)) = ∑ v, f (multiplier a v) := by
  let e := (Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha)).trans (π.trans (Equiv.mulRight₀ a ha))
  refine Fintype.sum_bijective e e.bijective _ _ fun v => ?_
  have he (v : X) : e v = π (v / a) * a := by simp [e, div_eq_mul_inv]
  by_cases hv : v = 0
  · simp [multiplier, hv, he, h₀, h₁]
  have hn : e v ≠ 0 := by
    rw [he]
    exact mul_ne_zero (h₀ ▸ π.injective.ne (div_ne_zero hv ha)) ha
  rw [multiplier, ite_eq_right hv, multiplier, ite_eq_right hn, he, mul_div_cancel_right₀ _ ha]

omit [DecidableEq X] in
/-- With unequal multipliers, the common data word makes the difference uniform. -/
private lemma sum_affine (A : X ≃+ X) {m : X} (hm : m ≠ 0) (t : X) (f : X → ℝ) :
    ∑ x, f (m * A x + t) = ∑ y, f y :=
  Equiv.sum_comp ((A.toEquiv.trans (Equiv.mulLeft₀ m hm)).trans (Equiv.addRight t)) f

private lemma sum_gap (π : Equiv.Perm X) (h₀ : π 0 = 0) (h₁ : π 1 = 1)
    (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c w i : X) (f : X → X → ℝ)
    (flat : i = 0 → ∀ v z, f v z = f 0 z) :
    ∑ x, ∑ v, f v (gap π A a c w i v x) =
      ∑ x, ∑ v, f v (gap (Equiv.refl X) A a c w i v x) := by
  by_cases hi : i = 0
  · specialize flat hi
    subst i
    simp only [gap, Equiv.refl_apply, add_zero, sub_self, zero_mul, zero_add,
      add_sub_cancel_right, flat]
    exact sum_congr rfl fun _ _ => sum_multiplier π h₀ h₁ ha (fun d => f 0 (d * A w))
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [gap, Equiv.refl_apply]
  by_cases h : multiplier a (v + i) = multiplier a v
  · simp only [h, collision ha hi h, h₁]
  exact (sum_affine A (sub_ne_zero.mpr (π.injective.ne h)) _ (f v)).trans
    (sum_affine A (sub_ne_zero.mpr h) _ (f v)).symm

variable [Fintype I]

private lemma sum_relabel (π : Equiv.Perm X) (h₀ : π 0 = 0) (h₁ : π 1 = 1)
    (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (L : (X × X × I) ≃+ (X × X × I)) (w i : X) (j : I) (T : X × X × I → ℝ) :
    let P := relabel π h₀ F g A ha c L
    let Q := relabel (Equiv.refl X) rfl F g A ha c L
    ∑ u, T (P (u + (w, i, j)) - P u) = ∑ u, T (Q (u + (w, i, j)) - Q u) := by
  let f := fun v z => ∑ _ : I, T (L (F (v + i) - F v, z, j + (g (v + i) - g v)))
  have total (σ : Equiv.Perm X) (hs : σ 0 = 0) :
      let R := relabel σ hs F g A ha c L
      ∑ u, T (R (u + (w, i, j)) - R u) = ∑ x, ∑ v, f v (gap σ A a c w i v x) := by
    intro R
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    exact sum_congr rfl fun b _ => congrArg T (derivative σ hs F g A ha c L x v b w i j)
  refine (total π h₀).trans ((sum_gap π h₀ h₁ A ha c w i f ?_).trans
    (total (Equiv.refl X) rfl).symm)
  intro hi v z
  simp [f, hi]

variable [DecidableEq I]

/-- Fixing the repeated multiplier preserves every entry of the difference kernel. -/
theorem kernel_relabel (π : Equiv.Perm X) (h₀ : π 0 = 0) (h₁ : π 1 = 1)
    (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X} (ha : a ≠ 0) (c : X)
    (L : (X × X × I) ≃+ (X × X × I)) :
    kernel (relabel π h₀ F g A ha c L) = kernel (repeated F g A ha c L) := by
  have id_eq : relabel (Equiv.refl X) rfl F g A ha c L = repeated F g A ha c L := by
    ext <;> rfl
  rw [← id_eq]
  funext ⟨w, i, j⟩ y
  exact congrArg (fun z : ℝ => z / Fintype.card (X × X × I))
    (sum_relabel π h₀ h₁ F g A ha c L w i j (fun z => if z = y then 1 else 0))

variable [CharP X 2]

/-- Inversion followed by the Frobenius automorphism. -/
noncomputable def inverseSquare (X : Type*) [Field X] [Fintype X] [CharP X 2] : Equiv.Perm X :=
  (Equiv.inv X).trans (frobeniusEquiv X 2).toEquiv

/-- Replace the nonzero-tag rule `v / a` by `(a / v) ^ 2`. -/
noncomputable def hybrid (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X)
    {a : X} (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) :
    Equiv.Perm (X × X × I) :=
  relabel (inverseSquare X) (by simp [inverseSquare]) F g A ha c L

omit [Fintype I] [DecidableEq I] in
/-- The explicit forward map, including the offset at the zero tag. -/
theorem hybrid_apply (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X}
    (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) (x v : X) (b : I) :
    hybrid F g A ha c L (x, v, b) =
      L (F v, (if v = 0 then 1 else (a / v) ^ 2) * A x + (if v = 0 then c else 0), b + g v) := by
  by_cases hv : v = 0 <;>
    simp [hybrid, relabel, inverseSquare, multiplier, hv, frobenius_def, ← inv_pow, inv_div]

/-- The inverse-square rule has the same difference kernel as `repeated`. -/
theorem kernel_hybrid (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X}
    (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) :
    kernel (hybrid F g A ha c L) = kernel (repeated F g A ha c L) :=
  kernel_relabel (inverseSquare X) _ (by simp [inverseSquare]) F g A ha c L

/-- Every initial difference has the same distribution at every step. -/
theorem diffLaw_hybrid (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X}
    (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) :
    diffLaw (hybrid F g A ha c L) = diffLaw (repeated F g A ha c L) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [diffLaw, ih, kernel_hybrid]

/-- The spectral decay rate transfers without any loss. -/
theorem rate_hybrid (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X}
    (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) :
    rate (hybrid F g A ha c L) = rate (repeated F g A ha c L) := by
  unfold rate centered
  rw [kernel_hybrid]

/-- The same one-step factor, decay estimate and all-step distance bound hold. -/
theorem fastMixing_hybrid (F : Equiv.Perm X) (g : X → I) (A : X ≃+ X) {a : X}
    (ha : a ≠ 0) (c : X) (L : (X × X × I) ≃+ (X × X × I)) (r : ℝ) (l d : ℕ) (C : ℝ) :
    Fast.FastMixing (hybrid F g A ha c L) r l d C ↔
      Fast.FastMixing (repeated F g A ha c L) r l d C := by
  simp only [Fast.FastMixing, Contracts, worst, kernel_hybrid, diffLaw_hybrid, rate_hybrid]

end KeyAlternating.CompactMultiplier
