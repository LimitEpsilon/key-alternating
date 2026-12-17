import KeyAlternating.Compact.OddOrbitDefs

/-!
# Disjoint inversion edges

Translation and inversion preserve each six-word set. Every eligible
word therefore belongs to a set with a unique first marker, so the
local ranking test retains at least one sixth of the candidates.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

omit [CharP K 2] in
private lemma six_self (z : K) : z ∈ six z := by simp [six]

omit [CharP K 2] in
private lemma six_card (z : K) : #(six z) ≤ 6 := by
  unfold six
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_insert_le _ _).trans (by simp)

private lemma six_translate (z : K) : six (z+1) = six z := by
  ext x
  simp only [six, mem_insert, mem_singleton, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    or_comm, or_left_comm, or_assoc]

private lemma six_inv (z : K) : six z⁻¹ = six z := by
  by_cases h : z = 0
  · rw [h, inv_zero]
  by_cases h' : z = 1
  · rw [h', inv_one]
  have p : (z⁻¹+1)⁻¹ = (z+1)⁻¹+1 := partner_eq h h'
  ext x
  simp only [six, mem_insert, mem_singleton, inv_inv, p, add_assoc, CharTwo.add_self_eq_zero,
    add_zero, or_comm, or_left_comm]

private lemma same_six {z w : K} (h : w ∈ six z) : six w = six z := by
  simp only [six, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [six_translate, six_inv]

omit [DecidableEq K] in
lemma shared_iff (z : K) : z+1 = partner K z ↔ z⁻¹ + (z+1)⁻¹ = 1 := by
  rw [partner_apply, ← inv_eq_iff_eq_inv, add_comm z⁻¹ 1, ← CharTwo.sub_eq_add 1 z⁻¹,
    eq_sub_iff_add_eq, add_comm]

omit [DecidableEq K] in
private lemma distinct_inverse {z : K} (h : z+1 ≠ partner K z) :
    z⁻¹ ≠ z ∧ z⁻¹ ≠ z+1 := by
  constructor
  · intro eq
    apply h
    by_cases hn : z = 0
    · simp [hn, partner_apply]
    have hs : z^2 = (1:K)^2 := by
      rw [one_pow, sq]
      simpa only [eq] using mul_inv_cancel₀ hn
    have hz : z = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
      · exact h
      simpa [CharTwo.neg_eq] using h
    simp [hz, partner_apply, CharTwo.add_self_eq_zero]
  · intro eq
    apply h
    rw [partner_apply, eq, add_assoc, CharTwo.add_self_eq_zero, add_zero, eq]

variable [Fintype K] {rank : K ≃ Fin (Fintype.card K)} {X : K → ℝ} {b : Bool}

omit [CharP K 2] in
private lemma marker_unique {z w : K} (hz : z ∈ markers rank X b) (hw : w ∈ markers rank X b)
    (h : six z = six w) : z = w := by
  obtain ⟨az,bz⟩ := mem_filter.mp hz
  obtain ⟨aw,bw⟩ := mem_filter.mp hw
  exact rank.injective (le_antisymm (bz w (h.symm ▸ six_self w) aw) (bw z (h ▸ six_self z) az))

theorem markers_cover (rank : K ≃ Fin (Fintype.card K)) (X : K → ℝ) (b : Bool) :
    #(eligible X b) ≤ #(markers rank X b) * 6 := by
  have sub : eligible X b ⊆ (markers rank X b).biUnion six := by
    intro z hz
    obtain ⟨w,hw,least⟩ := exists_min_image (six z ∩ eligible X b) rank
      ⟨z,mem_inter.mpr ⟨six_self z,hz⟩⟩
    obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
    have eq := same_six hw₁
    refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw₂,?_⟩, by rw [eq]; exact six_self z⟩
    exact fun x hx ax => least x (mem_inter.mpr ⟨eq ▸ hx,ax⟩)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun x _ => six_card x)).trans (by simp)

variable {c : SwitchCut K}
local notation "B" => (switchSites rank X c)

private lemma endpoint_marker {z : K} (hz : z ∈ endpoints B) :
    ∃ w ∈ markers rank X c.1, six w = six z ∧ (w = z ∨ w = z+1) := by
  rcases (mem_endpoints _ _).mp hz with h|h
  · exact ⟨z,(mem_filter.mp h).1,rfl,Or.inl rfl⟩
  exact ⟨z+1,(mem_filter.mp h).1,six_translate z,Or.inr rfl⟩

lemma endpoints_eligible {z : K} (hz : z ∈ endpoints B) : z ∈ eligible X c.1 := by
  obtain ⟨w,hw,_,h⟩ := endpoint_marker hz
  have e := (mem_filter.mp hw).1
  rcases h with rfl|h
  · exact e
  subst w
  simp only [eligible, mem_filter, mem_univ, true_and, add_assoc, CharTwo.add_self_eq_zero,
    add_zero] at e ⊢
  refine ⟨e.2.1, e.1, ?_⟩
  intro eq
  apply e.2.2
  have es := (shared_iff z).mp eq
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using
    (shared_iff (z+1)).mpr (by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm, es])

lemma endpoints_count :
    #(endpoints B) = 2*#B := by
  refine card_endpoints _ fun x hx hy => ?_
  have eq := marker_unique (mem_filter.mp hy).1 (mem_filter.mp hx).1 (six_translate x)
  exact one_ne_zero (add_left_cancel (eq.trans (add_zero x).symm))

lemma endpoints_separate {z : K} (hz : z ∈ endpoints B) : z⁻¹ ∉ endpoints B := by
  intro hi
  obtain ⟨w,hw,ew,h⟩ := endpoint_marker hz
  obtain ⟨v,hv,ev,g⟩ := endpoint_marker hi
  have same := marker_unique hw hv (ew.trans ((six_inv z).symm.trans ev.symm))
  obtain ⟨h₀,h₁⟩ := distinct_inverse (mem_filter.mp (endpoints_eligible hz)).2.2.2
  subst v
  rcases h with h|h <;> rcases g with g|g
  · exact h₀ (g.symm.trans h)
  · apply h₁
    calc
      _ = z⁻¹+1+1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = z+1 := congrArg (·+1) (g.symm.trans h)
  · exact h₁ (g.symm.trans h)
  · exact h₀ (add_right_cancel (g.symm.trans h))

end KeyAlternating.CompactOdd
