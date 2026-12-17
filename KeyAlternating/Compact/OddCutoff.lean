import KeyAlternating.Compact.OddProfilesDefs

/-!
# Choosing eight signed cutoffs

The order on words is arbitrary and fixed in advance. Each cutoff is one sign
and one integer in [0,r]. The sum over the flipped sites is a sum over just
eight types, with the signed multiplicity requested for each type.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

abbrev Slot := Bool × Bool × Bool
abbrev Cuts (K : Type*) [Fintype K] := Slot → Bool × Fin (Fintype.card K + 1)

variable {K : Type*} [Field K] [Fintype K]
    (rank : K ≃ Fin (Fintype.card K)) (X T : K → ℝ)

/-- The sign at the forward neighbor for this type. -/
def fwd (w : Slot) := if w.1 = w.2.1 then w.2.2 else true

/-- The sign at the reverse neighbor for this type. -/
def rev (w : Slot) := if w.1 = w.2.1 then true else w.2.2

noncomputable def candidates (w : Slot) (t : Bool) : Finset K :=
  profile X T w.1 w.2.1 (w.1 ^^ w.2.1) t (fwd w) (rev w)

noncomputable def batch (c : Cuts K) (w : Slot) : Finset K :=
  (candidates X T w (c w).1).filter (fun z => (rank z).val < (c w).2.val)

variable [DecidableEq K]

noncomputable def sites (c : Cuts K) : Finset K := univ.biUnion (batch rank X T c)

noncomputable def corrected (c : Cuts K) (x : K) : ℝ :=
  if x ∈ sites rank X T c then -T x else T x

omit [DecidableEq K] in
lemma mem_batch {c : Cuts K} {w : Slot} {z : K} (hz : z ∈ batch rank X T c w) :
    X z = pm w.1 ∧ X z⁻¹ = pm w.2.1 ∧ X (z+1)⁻¹ = pm (w.1 ^^ w.2.1) ∧
    T z = pm (c w).1 ∧ T (z+1) = pm (fwd w) ∧ T (partner K z) = pm (rev w) := by
  exact (mem_filter.mp (mem_filter.mp hz).1).2

omit [DecidableEq K] in
lemma batches_disjoint (c : Cuts K) : (↑(univ : Finset Slot) : Set Slot).PairwiseDisjoint
    (batch rank X T c) := by
  rintro ⟨i,j,u⟩ _ ⟨i',j',u'⟩ _ ne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,b,_,_,p,q⟩ := mem_batch rank X T hz
  obtain ⟨a',b',_,_,p',q'⟩ := mem_batch rank X T hz'
  have ei : i = i' := (pm_eq _ _).mp (a.symm.trans a')
  have ej : j = j' := (pm_eq _ _).mp (b.symm.trans b')
  subst i' j'
  apply ne
  have eu : u = u' := by
    by_cases h : i = j
    · simpa [fwd, h, pm_eq] using p.symm.trans p'
    · simpa [rev, h, pm_eq] using q.symm.trans q'
  rw [eu]

omit [Field K] in
lemma initial_count (S : Finset K) (n b : ℕ)
    (hn : n ≤ #(S.filter fun x => (rank x).val < b)) :
    ∃ l ≤ b, #(S.filter fun x => (rank x).val < l) = n := by
  induction b with
  | zero =>
    simp at hn
    exact ⟨0,le_rfl,by simp [hn]⟩
  | succ b ih =>
    by_cases h : n ≤ #(S.filter fun x => (rank x).val < b)
    · obtain ⟨l,hl,hc⟩ := ih h
      exact ⟨l,Nat.le_succ_of_le hl,hc⟩
    let U := S.filter (fun x => (rank x).val = b)
    have small : #U ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact rank.injective (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have sub : (S.filter fun x => (rank x).val < b+1) ⊆
        (S.filter fun x => (rank x).val < b) ∪ U := by
      intro x hx
      obtain ⟨hS,hb⟩ := mem_filter.mp hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hS,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hS,h⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    exact ⟨b+1,le_rfl,by omega⟩

def minus (n : ℤ) : Bool := decide (n < 0)

lemma signed_count (n : ℤ) : (n.natAbs : ℝ) * pm (minus n) = n := by
  have h : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h]
  by_cases hn : n < 0
  · simp [minus,hn,pm,abs_of_neg (show (n:ℝ) < 0 by exact_mod_cast hn)]
  · simp [minus,hn,pm,abs_of_nonneg (show (0:ℝ) ≤ n by exact_mod_cast not_lt.mp hn)]

structure Realizes (c : Cuts K) (n : Slot → ℤ) : Prop where
  sign : ∀ w, (c w).1 = minus (n w)
  size : ∀ w, #(batch rank X T c w) = (n w).natAbs

theorem choose_cuts (n : Slot → ℤ)
    (enough : ∀ w, (n w).natAbs ≤ #(candidates X T w (minus (n w)))) :
    ∃ c : Cuts K, Realizes rank X T c n := by
  have pick (w : Slot) : ∃ l ≤ Fintype.card K,
      #((candidates X T w (minus (n w))).filter fun x => (rank x).val < l) = (n w).natAbs := by
    apply initial_count
    simpa using enough w
  choose l le eq using pick
  exact ⟨fun w => (minus (n w),⟨l w,Nat.lt_succ_of_le (le w)⟩),fun _ => rfl,eq⟩

variable {rank X T} {n : Slot → ℤ} {c : Cuts K}

theorem Realizes.total (h : Realizes rank X T c n) :
    #(sites rank X T c) = ∑ w, (n w).natAbs := by
  rw [sites,card_biUnion (batches_disjoint rank X T c)]
  exact sum_congr rfl fun w _ => h.size w

theorem Realizes.sum (h : Realizes rank X T c n) (f : K → ℝ) (g : Slot → ℝ)
    (hf : ∀ w, ∀ z ∈ batch rank X T c w, f z = T z * g w) :
    ∑ z ∈ sites rank X T c, f z = ∑ w, (n w : ℝ) * g w := by
  rw [sites,sum_biUnion (batches_disjoint rank X T c)]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl (fun z hz => (hf w z hz).trans (by
    rw [(mem_batch rank X T hz).2.2.2.1] : T z * g w = pm (c w).1 * g w))]
  rw [sum_const,nsmul_eq_mul,h.size,h.sign,← mul_assoc,signed_count]

end KeyAlternating.CompactOdd
