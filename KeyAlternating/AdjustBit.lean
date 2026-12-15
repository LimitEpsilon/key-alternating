import KeyAlternating.BitGroups

/-!
# Adjusting the bit sign

For each selected group, a second group can absorb the change in the other sum.
We choose the sign of this change to reduce the second error.
-/

open Finset
set_option linter.unusedSectionVars false

namespace KeyAlternating.Fast

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
local notation "r" => (Fintype.card K : ℝ)

namespace Tag

variable {A B D : Tag K} {e : K} {X : K → ℝ} {s : ℝ} {m k : ℕ}

lemma sq_sign {a : ℝ} (ha : |a| = 1) : a*a = 1 := by rw [← sq,← sq_abs a,ha,one_pow]

lemma bit_step {t : ℝ} (he : e ≠ 0) (f : Flat e X (X ∘ A.F) A.τ t)
    (big : 1200*t+256 < r) (F : Equiv.Perm K) (g : A.F = F) :
    CanTune (fun B => B.F = F) (bitError X e s) A := by
  intro i
  let j := i.elim id (fun _ => (false,false))
  let k := i.elim (fun _ => false) id
  let u := direction (bitError X e s A (.inl j))
  let v := direction (bitError X e s A (.inr k))
  have hu : |u| = 1 := dir_abs _
  have hv : |v| = 1 := dir_abs _
  obtain ⟨x,_,hx,hc,hc',hτ,hτ'⟩ := pick f big (pm_abs j.1) (pm_abs j.2)
    (show |pm j.2 * pm k| = 1 by simp [abs_mul,pm_abs]) hu
    (show |u*v| = 1 by simp [abs_mul,hu,hv]) ∅ (by simp)
  have left (a : Bool × Bool) : bitError X e s (A.flip x) (.inl a) =
      bitError X e s A (.inl a) - (if j=a then 2*u else 0) := by
    simp only [flip_left,hx,hc,hτ,pm_eq,Prod.ext_iff]
  have right (a : Bool) : bitError X e s (A.flip x) (.inr a) =
      bitError X e s A (.inr a) - (if k=a then 4*v else 0) := by
    rw [flip_right he,hc,hc',hτ,hτ',← mul_assoc,sq_sign (pm_abs _),one_mul,
      ← mul_assoc u,sq_sign hu,one_mul]
    simp only [pm_eq]
  have l : |bitError X e s (A.flip x) (.inl j)| ≤ max 8 (|bitError X e s A (.inl j)|-1) := by
    rw [left,ite_eq_left rfl]
    exact move _ _ (by norm_num) (by norm_num)
  have p : |bitError X e s (A.flip x) (.inr k)| ≤ max 8 (|bitError X e s A (.inr k)|-1) := by
    rw [right,ite_eq_left rfl]
    exact move _ _ (by norm_num) (by norm_num)
  refine ⟨_,flip_near A x,g,?_,?_⟩
  · cases i
    · exact l
    · exact p
  · rintro (a|a)
    · by_cases h : j=a
      · subst a; exact weaken l
      rw [left,ite_eq_right h,sub_zero]
      exact le_max_right _ _
    · by_cases h : k=a
      · subst a; exact weaken p
      rw [right,ite_eq_right h,sub_zero]
      exact le_max_right _ _

theorem adjust_bit {t : ℝ} (he : e ≠ 0) (hs : 1 ≤ s) (ht : s ≤ t) (hx : Sign X)
    (f : Flat e X (X ∘ A.F) A.τ t) (big : 1200*budget t+256 < r) :
    ∃ B m, A.Near B m ∧ t+m ≤ budget t ∧ B.F = A.F ∧ ∀ i, |bitError X e s B i| ≤ 8 := by
  refine tune _ _ (by simp [GroupIndex]) rfl (hs.trans ht) (bit_start (by linarith) ht hx f) ?_
  exact fun _ _ h u => bit_step he (h.flat f) (by linarith) A.F

end Tag
end KeyAlternating.Fast
