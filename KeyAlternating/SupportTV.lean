import KeyAlternating.Radius
import KeyAlternating.InverseUpper

/-!
# One-step distance and derivative supports

A large entry in a difference row forces a small support. For a permutation
obtained by editing inversion, only the exceptional inverse entry and the
edited inputs can contribute to the excess over two per supported output.
-/

open Finset

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
    (P : Equiv.Perm V) {a : V}
local notation "N" => (Fintype.card V : ℝ)

/-- The attainable output differences in row a. -/
def rowSupport (a : V) : Finset V := {b | 0 < ddt P a b}

/-- Every supported entry has mass at least the uniform mass. -/
theorem tv_one_eq_support (ha : a ≠ 0) :
    tv (diffLaw P 1 a) (unifNZ V) = 1 - (#(rowSupport P a) : ℝ) / (N-1) := by
  have hn : 2 ≤ N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V),a,Ne.symm ha⟩
  have hn' : 1 < N := by linarith
  have step : diffLaw P 1 a = kernel P a := by funext b; simp [diffLaw,ite_mul]
  have point (b : V) : |kernel P a b - unifNZ V b| =
      kernel P a b + unifNZ V b - 2 * (if 0 < ddt P a b then (1:ℝ) else 0) / (N-1) := by
    by_cases hb : 0 < ddt P a b
    · have nz : b ≠ 0 := by rintro rfl; simp [ddt_zero_right P ha] at hb
      have h2 : (2:ℝ) ≤ ddt P a b := by
        have := ddt_ne_one P ha b
        exact_mod_cast (by omega : 2 ≤ ddt P a b)
      have le : 1/(N-1) ≤ kernel P a b := by
        rw [kernel_eq,div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      rw [unifNZ,ite_eq_right nz,abs_of_nonneg (sub_nonneg.mpr le),ite_eq_left hb]
      ring
    · have hnz : 0 ≤ unifNZ V b := by unfold unifNZ; split_ifs <;> positivity
      simp [kernel_eq,show ddt P a b = 0 by omega,abs_of_nonneg hnz]
  rw [step,tv]
  simp_rw [point]
  have hrow : ∑ b, kernel P a b = 1 := sum_law _
  rw [sum_sub_distrib,sum_add_distrib,hrow,sum_uniform hn',← sum_div,← mul_sum,sum_boole]
  unfold rowSupport
  ring

/-- All supported outputs except the selected one require at least two inputs each. -/
lemma support_le_of_ddt (ha : a ≠ 0) (b : V) :
    2 * #(rowSupport P a) + ddt P a b ≤ Fintype.card V + 2 := by
  have point (y : V) : 2 * (if 0 < ddt P a y then 1 else 0) +
      (if y = b then ddt P a b else 0) ≤ ddt P a y + (if y = b then 2 else 0) := by
    have h := ddt_ne_one P ha y
    by_cases hy : y = b
    · subst y; split_ifs <;> omega
    · split_ifs <;> omega
  have h := sum_le_sum (s := univ) (fun y _ => point y)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_ddt_right] at h
  simp only [sum_ite_eq',mem_univ,ite_true] at h
  rw [rowSupport,card_filter]
  exact h

/-- A weighted lower bound on worst-start distance from just one entry. -/
theorem worst_one_ge_ddt (ha : a ≠ 0) (b : V) :
    1 - (N+2-ddt P a b) / (2*(N-1)) ≤ worst P 1 := by
  have hn : 1 < N := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨(0 : V),a,Ne.symm ha⟩
  refine le_trans ?_ (tv_le_worst P 1 ha)
  rw [tv_one_eq_support P ha]
  have h : 2 * (#(rowSupport P a):ℝ) + ddt P a b ≤ N + 2 :=
    by exact_mod_cast support_le_of_ddt P ha b
  apply sub_le_sub_left
  field_simp
  linarith

namespace Even

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Module (ZMod 2) K]
    {n : ℕ} (hK : Fintype.card K = 2^n) (hn : n ≠ 0)
    (A : Equiv.Perm K) (S : Finset K) (same : ∀ x, x ∉ S → A x = x⁻¹)

local notation "q" => (Fintype.card K : ℝ)

include hK hn same

/-- Only the exceptional output of inversion and the at most 2|S| affected
inputs can increase the total beyond two per supported output. -/
lemma edited_support {a : K} (ha : a ≠ 0) :
    Fintype.card K ≤ 2 * #(rowSupport A a) + 2 + 2 * #S := by
  let T := S ∪ S.map (Equiv.addRight a).toEmbedding
  have size : #T ≤ 2 * #S := (card_union_le _ _).trans (by rw [card_map,two_mul])
  let changed := fun b => #{x ∈ T | A (x+a) - A x = b}
  have total : ∑ b, changed b = #T := by
    simp only [changed,card_filter]
    rw [sum_comm]
    simp
  have le (b : K) : ddt A a b ≤ ddt (invPerm K) a b + changed b := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    have eq := (mem_filter.mp hx).2
    by_cases ht : x ∈ T
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,eq⟩)
    have h₀ := same x (fun h => ht (mem_union_left _ h))
    have h₁ := same (x+a) (fun h => ht (mem_union_right _ (mem_map.mpr
      ⟨_,h,show x+a+a=x by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]⟩)))
    rw [h₀,h₁] at eq
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have point (b : K) : ddt A a b ≤ 2 * (if 0 < ddt A a b then 1 else 0) +
      (if b = a⁻¹ then 2 else 0) + changed b := by
    by_cases h : 0 < ddt A a b
    · have hb : b ≠ 0 := by rintro rfl; simp [ddt_zero_right A ha] at h
      rw [ite_eq_left h]
      refine (le b).trans (Nat.add_le_add_right ?_ _)
      rw [ddt_inv hK hn ha hb]
      have eq : a * b = 1 ↔ b = a⁻¹ :=
        ⟨eq_inv_of_mul_eq_one_right,fun e => e ▸ mul_inv_cancel₀ ha⟩
      simp only [eq]
      split_ifs <;> decide
    · omega
  have h := sum_le_sum (s := univ) (fun b _ => point b)
  rw [sum_ddt_right,sum_add_distrib,sum_add_distrib,← mul_sum,total,
    sum_ite_eq',ite_eq_left (mem_univ _)] at h
  rw [rowSupport,card_filter]
  exact h.trans (Nat.add_le_add_left size _)

/-- The one-step error of an edited inverse at any starting difference. -/
theorem worst_one_edited :
    worst A 1 ≤ 1 - (q - 2 - 2 * #S) / (2 * (q - 1)) := by
  have hn' : (2:ℝ) ≤ q := by exact_mod_cast Fintype.one_lt_card
  apply worst_le
  · rw [sub_nonneg,div_le_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℝ) #S]
  intro x hx
  rw [tv_one_eq_support A hx]
  have le : q ≤ 2 * (#(rowSupport A x):ℝ) + 2 + 2 * #S :=
    by exact_mod_cast edited_support hK hn A S same hx
  apply sub_le_sub_left
  have hq : 0 < q-1 := by linarith
  field_simp
  linarith

/-- A sufficiently heavy transition makes the competitor worse at one step. -/
theorem one_step_comparison (Q : Equiv.Perm K) {a b : K} (ha : a ≠ 0)
    (heavy : 4 + 2 * #S < ddt Q a b) : worst A 1 < worst Q 1 := by
  refine lt_of_le_of_lt (worst_one_edited hK hn A S same) ?_
  refine lt_of_lt_of_le ?_ (worst_one_ge_ddt Q ha b)
  have hn' : (2:ℝ) ≤ q := by exact_mod_cast Fintype.one_lt_card
  have big : 4 + 2 * (#S:ℝ) < ddt Q a b := by exact_mod_cast heavy
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

end Even
end KeyAlternating
