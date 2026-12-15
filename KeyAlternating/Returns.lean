import KeyAlternating.Decay

/-!
# The two returns to the leading coordinates

The recurrence has 3 parts. Two bounds on compositions of the maps control
the effect of the other coordinates on the leading coordinates.
-/

namespace KeyAlternating.Fast

variable {E V X H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
  [NormedAddCommGroup X] [NormedAddCommGroup H]

/-- The maps for one step. The maps `Φ` and `L` include the permutation of the indices. -/
structure Update (E V X H : Type*) [NormedAddCommGroup X] [NormedAddCommGroup H]
    [NormedAddCommGroup V] where
  main : E → E
  next : E × V → E
  Y : X →+ V
  Φ : E × V → X
  L : H →+ X
  Γ : E × V → H
  G : X → H

namespace Update

variable (F : Update E V X H) (K δ : ℝ)

/-- The norm bounds for the component maps. -/
structure Components : Prop where
  large : 1 ≤ K
  pos : 0 ≤ δ
  small : δ ≤ 1
  lipschitz : ∀ x y, ‖F.main x - F.main y‖ ≤ K * ‖x - y‖
  leading : ∀ w, ‖F.next w‖ ≤ K * ‖w‖
  perturb : ∀ w, ‖F.next w - F.main w.1‖ ≤ K * (δ * ‖w‖ + ‖w.2‖)
  test : ∀ x, ‖F.Y x‖ ≤ K * ‖x‖
  data : ∀ w, ‖F.Φ w‖ ≤ K * ‖w‖
  transfer : ∀ h, ‖F.L h‖ ≤ K * ‖h‖
  column : ∀ w, ‖F.Γ w‖ ≤ K * ‖w‖
  remainder : ∀ x, ‖F.G x‖ ≤ K * (δ * ‖x‖)

/-- The two small compositions complete the bounds needed for decay. -/
structure Bounds : Prop extends F.Components K δ where
  first : ∀ w, ‖F.Y (F.Φ w)‖ ≤ K * (δ * ‖w‖)
  second : ∀ w, ‖F.Y (F.L (F.Γ w))‖ ≤ K * (δ * ‖w‖)

variable (z : ℕ → E) (x : ℕ → X) (h : ℕ → H)

/-- One step uses the leading coordinates and the tests on the data. -/
structure Orbit : Prop where
  leading : ∀ i, z (i+1) = F.next (z i, F.Y (x i))
  data : ∀ i, x (i+1) = F.Φ (z i, F.Y (x i)) + F.L (h i)
  column : ∀ i, h (i+1) = F.Γ (z i, F.Y (x i)) + F.G (x i)

/-- The size of the state includes the tests on the data. -/
noncomputable def size (i : ℕ) : ℝ :=
  max ‖(z i, F.Y (x i))‖ (max ‖x i‖ ‖h i‖)

variable {F K δ z x h}

local notation "U" => F.size z x h

lemma size_bounds (F : Update E V X H) (z : ℕ → E) (x : ℕ → X) (h : ℕ → H) (i : ℕ) :
    ‖(z i, F.Y (x i))‖ ≤ F.size z x h i ∧ ‖x i‖ ≤ F.size z x h i ∧
      ‖h i‖ ≤ F.size z x h i := by
  simp only [size]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The component bounds control growth in 1 step. -/
lemma growth (b : F.Bounds K δ) (o : F.Orbit z x h) (i : ℕ) :
    U (i+1) ≤ 2*K^2 * U i := by
  obtain ⟨hw,hx,hh⟩ := size_bounds F z x h i
  have hk := b.large
  have kd := b.pos
  have hu := (norm_nonneg _).trans hx
  have e : K * U i + K * U i ≤ 2*K^2 * U i := by
    nlinarith [mul_nonneg (show 0 ≤ K^2-K by nlinarith) hu]
  have dx : ‖x (i+1)‖ ≤ K * U i + K * U i := by
    rw [o.data]
    exact (norm_add_le _ _).trans (add_le_add
      ((b.data _).trans (by gcongr)) ((b.transfer _).trans (by gcongr)))
  apply max_le
  · rw [Prod.norm_def]
    apply max_le
    · change ‖z (i+1)‖ ≤ _
      rw [o.leading]
      exact (b.leading _).trans ((show K * ‖(z i, F.Y (x i))‖ ≤ K * U i by gcongr).trans
        ((le_add_of_nonneg_right (by positivity)).trans e))
    · exact (b.test _).trans ((mul_le_mul_of_nonneg_left dx (by positivity)).trans
        (le_of_eq (by ring)))
  · refine max_le (dx.trans e) ?_
    rw [o.column]
    have hd := (mul_le_of_le_one_left (norm_nonneg (x i)) b.small).trans hx
    exact (norm_add_le _ _).trans ((add_le_add ((b.column _).trans (by gcongr))
      ((b.remainder _).trans (by gcongr))).trans e)

/-- After 2 steps each test is small relative to the initial size. -/
lemma returns (b : F.Bounds K δ) (o : F.Orbit z x h) (i : ℕ) :
    ‖F.Y (x (i+2))‖ ≤ (3*K^3+K) * δ * U i := by
  have hk := b.large
  have hd := b.pos
  have hw := (size_bounds F z x h i).1
  have hx := (size_bounds F z x h i).2.1
  have hw' := (size_bounds F z x h (i+1)).1.trans (growth b o i)
  rw [o.data (i+1), o.column, map_add, map_add, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (b.first _) ((norm_add_le _ _).trans
    (add_le_add (b.second _) ((b.test _).trans
      (mul_le_mul_of_nonneg_left ((b.transfer _).trans
        (mul_le_mul_of_nonneg_left (b.remainder _) (by positivity))) (by positivity)))))).trans ?_)
  calc
    _ ≤ K * (δ * (2*K^2 * U i)) + (K * (δ * U i) + K * (K * (K * (δ * U i)))) := by
      gcongr
    _ = _ := by ring

/-- Only the remainder can pass a large data vector directly to the next column. -/
lemma next_size (b : F.Bounds K δ) (o : F.Orbit z x h) (i : ℕ) :
    U (i+1) ≤ K^2 * (‖(z i, F.Y (x i))‖ + ‖h i‖ + δ * U i) := by
  have hk := b.large
  have hd := b.pos
  have hx := (size_bounds F z x h i).2.1
  have hu := (norm_nonneg _).trans hx
  let a := ‖(z i, F.Y (x i))‖ + ‖h i‖ + δ * U i
  have ha : 0 ≤ a := by unfold a; positivity
  have e : K * a ≤ K^2 * a := by gcongr; nlinarith
  have dx : ‖x (i+1)‖ ≤ K * a := by
    rw [o.data]
    refine (norm_add_le _ _).trans ((add_le_add (b.data _) (b.transfer _)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply max_le
  · rw [Prod.norm_def]
    apply max_le
    · change ‖z (i+1)‖ ≤ _
      rw [o.leading]
      refine (b.leading _).trans (le_trans ?_ e)
      unfold a
      gcongr
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    · exact (b.test _).trans ((mul_le_mul_of_nonneg_left dx (by positivity)).trans
        (le_of_eq (by unfold a; ring)))
  · refine max_le (dx.trans e) ?_
    rw [o.column]
    refine (norm_add_le _ _).trans ((add_le_add (b.column _) (b.remainder _)).trans
      (le_trans ?_ e))
    rw [← mul_add]
    unfold a
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)

/-- A common constant for the error and the size after 4 steps. -/
noncomputable def constant (K : ℝ) : ℝ :=
  let D := 2*K^2
  let J := 3*K^3+K
  max (max K D) (max (K*(D^2+J)) (K^2*(K*(1+J)+J*D + K*(1+J+D^2) + D^3)))

/-- The component bounds imply the estimates for cancellation. -/
theorem estimates (b : F.Bounds K δ) (o : F.Orbit z x h) :
    Estimates F.main (constant K) δ U (fun i => z (i+2)) := by
  let D := 2*K^2
  let J := 3*K^3+K
  have hk := b.large
  have hd := b.pos
  have hD : 0 ≤ D := by unfold D; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hu (i : ℕ) := (norm_nonneg _).trans (size_bounds F z x h i).2.1
  have cK : K ≤ constant K := (le_max_left _ D).trans (le_max_left _ _)
  have cD : D ≤ constant K := (le_max_right K _).trans (le_max_left _ _)
  have two (i : ℕ) : U (i+2) ≤ D^2 * U i := by
    rw [sq, mul_assoc]
    exact (growth b o (i+1)).trans (mul_le_mul_of_nonneg_left (growth b o i) hD)
  refine ⟨hk.trans cK, hd, hu, fun i => (growth b o i).trans
    (mul_le_mul_of_nonneg_right cD (hu _)), fun x y => (b.lipschitz x y).trans
    (mul_le_mul_of_nonneg_right cK (norm_nonneg _)), ?_, ?_⟩
  · intro i
    have hw := (size_bounds F z x h (i+2)).1.trans (two i)
    have hv := returns b o i
    change ‖z (i+2+1) - F.main (z (i+2))‖ ≤ _
    rw [o.leading]
    refine (b.perturb _).trans ?_
    calc
      _ ≤ K * (δ * (D^2 * U i) + (3*K^3+K) * δ * U i) := by gcongr
      _ = K * (D^2+J) * δ * U i := by unfold J; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hd) (hu _)
  · intro i
    let S := δ * U i + ‖z (i+2)‖
    have hl : δ * U i ≤ S := le_add_of_nonneg_right (norm_nonneg _)
    have hr : ‖z (i+2)‖ ≤ S := le_add_of_nonneg_left (mul_nonneg hd (hu _))
    have hs := (norm_nonneg _).trans hr
    have w₂ : ‖(z (i+2), F.Y (x (i+2)))‖ ≤ (1+J)*S := by
      rw [Prod.norm_def, add_mul, one_mul]
      refine max_le (hr.trans (le_add_of_nonneg_right (by positivity))) ?_
      refine (returns b o i).trans (le_trans ?_ (le_add_of_nonneg_left hs))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hl hJ
    have w₃ : ‖(z (i+3), F.Y (x (i+3)))‖ ≤ (K*(1+J)+J*D)*S := by
      rw [Prod.norm_def, add_mul]
      apply max_le
      · change ‖z (i+2+1)‖ ≤ _
        rw [o.leading, mul_assoc K]
        exact (b.leading _).trans ((mul_le_mul_of_nonneg_left w₂ (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
      · refine (returns b o (i+1)).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
        calc
          _ ≤ J * δ * (D * U i) := mul_le_mul_of_nonneg_left (growth b o i) (by positivity)
          _ = J * D * (δ * U i) := by ring
          _ ≤ _ := by gcongr
    have h₃ : ‖h (i+3)‖ ≤ K*(1+J+D^2)*S := by
      rw [o.column (i+2)]
      have hx := (size_bounds F z x h (i+2)).2.1.trans (two i)
      refine (norm_add_le _ _).trans ((add_le_add (b.column _) (b.remainder _)).trans ?_)
      calc
        _ ≤ K * ((1+J)*S) + K * (δ * (D^2 * U i)) := by gcongr
        _ = K * ((1+J)*S + D^2 * (δ * U i)) := by ring
        _ ≤ K * ((1+J)*S + D^2 * S) := by gcongr
        _ = _ := by ring
    have d₃ : δ * U (i+3) ≤ D^3 * S := by
      have e := (growth b o (i+2)).trans (mul_le_mul_of_nonneg_left (two i) hD)
      calc
        _ ≤ δ * (D * (D^2 * U i)) := mul_le_mul_of_nonneg_left e hd
        _ = D^3 * (δ * U i) := by ring
        _ ≤ _ := by gcongr
    refine (next_size b o (i+3)).trans ?_
    calc
      _ ≤ K^2 * ((K*(1+J)+J*D)*S + K*(1+J+D^2)*S + D^3*S) := by gcongr
      _ = K^2 * (K*(1+J)+J*D + K*(1+J+D^2) + D^3) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs

end Update
end KeyAlternating.Fast
