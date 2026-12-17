import KeyAlternating.Compact.Scale
import KeyAlternating.InitialOdd

/-!
# Choosing a scale from a binary Kloosterman value

Inversion pairs the sites with two negative signs, except possibly one.
The residue of the complete sum modulo eight therefore determines the
trace of its parameter. This gives an alternative to the orbit switch
when a value in the required interval and residue class is available.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast CompactMultiplier

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {n : ℕ} (hK : Fintype.card K = 2^n)

/-- A single value close to the square root of the word count in the class four modulo eight. -/
def OddValue (s : ℝ) : Prop :=
  ∃ t : K, t ≠ 0 ∧ (∃ k : ℤ, 1 + kloosterman hK t = 8*(k : ℝ) + 4) ∧
    |1 + kloosterman hK t - s| ≤ 4

variable [Module (ZMod 2) K]

/-- Squaring the argument permutes the nonzero summation variables by Frobenius. -/
theorem kloosterman_sq (t : K) : kloosterman hK (t^2) = kloosterman hK t := by
  have heq (x : K) : (frobeniusEquiv K 2).toEquiv x = x^2 :=
    (frobeniusEquiv_apply K 2 x).trans (frobenius_def 2 x)
  unfold kloosterman
  symm
  refine sum_equiv (frobeniusEquiv K 2).toEquiv ?_ ?_
  · intro x
    simp
  · intro x _
    rw [heq, ← inv_pow, ← mul_pow, ← CharTwo.add_sq, Even.psi_eq, Even.psi_eq, Gold.tr_sq hK]

/-- With the same coefficient on both signs, the extra summand at zero is one. -/
theorem phase_kloosterman {t : K} (ht : t ≠ 0) :
    ∑ x, phase hK t id x * phase hK t id x⁻¹ = 1 + kloosterman hK t := by
  let d := (Module.finBasis (ZMod 2) Unit).toDualEquiv.toAddEquiv
  have h := amplitude_scaled hK d ht (one_ne_zero : (1 : K) ≠ 0)
  rw [mul_one, kloosterman_sq] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun x _ => ?_
  simp only [phase, id_eq, map_zero, show chi 0 = 1 by rfl, Int.cast_one, one_mul,
    Even.psi_add, Int.cast_mul, scaledInv, Equiv.trans_apply, Equiv.mulLeft₀_apply]
  exact mul_comm _ _

private noncomputable def bothMinus (t : K) : Finset K :=
  univ.filter fun x => phase hK t id x = -1 ∧ phase hK t id x⁻¹ = -1

private lemma bothMinus_count (hn : n ≠ 0) {t : K} (ht : t ≠ 0) :
    4*(#(bothMinus hK t) : ℝ) = Fintype.card K + (1 + kloosterman hK t) := by
  have h₀ : ∑ x, phase hK t id x = 0 := by
    simp [phase, ← Int.cast_sum, Even.sum_psi_mul hK hn, ht]
  have h₁ : ∑ x : K, phase hK t id x⁻¹ = 0 :=
    (Equiv.sum_comp (Equiv.inv K) (phase hK t id)).trans h₀
  have h := sum_congr (s₁ := univ) rfl (fun x _ => indicator_pair
    (phase_abs hK t id x) (phase_abs hK t id x⁻¹)
    (by norm_num : |(-1 : ℝ)| = 1) (by norm_num : |(-1 : ℝ)| = 1))
  simp only [← mul_sum, sum_boole, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    card_univ, h₀, h₁, mul_zero, add_zero, neg_mul_neg, one_mul, phase_kloosterman hK ht] at h
  exact h

omit [Module (ZMod 2) K] in
/-- Inversion pairs the remaining sites after deleting its possible fixed point one. -/
private lemma bothMinus_even (t : K) : 2 ∣ #((bothMinus hK t).erase 1) := by
  have hz : ∑ _x ∈ (bothMinus hK t).erase 1, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => x⁻¹) (fun _ _ => by decide) ?_ ?_ (fun x _ => inv_inv x)
    · intro x hx _ hfix
      obtain ⟨h₁,hx⟩ := mem_erase.mp hx
      have h₀ : x ≠ 0 := by
        intro h
        have := (mem_filter.mp hx).2.1
        norm_num [phase, h, Even.psi, chi] at this
      exact (inv_eq_self₀.mp hfix).elim (fun h => h₁ (h.trans CharTwo.neg_one_eq_one))
        (fun h => h.elim h₀ h₁)
    · intro x hx
      obtain ⟨h₁,hx⟩ := mem_erase.mp hx
      obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
      exact mem_erase.mpr ⟨by simpa using h₁, mem_filter.mpr ⟨mem_univ _,hb,by simpa⟩⟩
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  simpa using hz

/-- The residue of the complete sum modulo eight distinguishes the two traces. -/
theorem kloosterman_mod_eight (hn : 3 ≤ n) {t : K} (ht : t ≠ 0) :
    ∃ k : ℤ, 1 + kloosterman hK t =
      8*(k : ℝ) + (if Gold.tr n t = 0 then 0 else 4) := by
  have hd : 8 ∣ Fintype.card K := by rw [hK]; exact pow_dvd_pow 2 hn
  obtain ⟨j,hj⟩ := hd
  obtain ⟨m,hm⟩ := bothMinus_even hK t
  have hj' : (Fintype.card K : ℝ) = 8*j := by exact_mod_cast hj
  have hm' : (#((bothMinus hK t).erase 1) : ℝ) = 2*m := by exact_mod_cast hm
  have h := bothMinus_count hK (by omega) ht
  refine ⟨(m : ℤ) - j, ?_⟩
  push_cast
  split_ifs with hz
  · have h₁ : (1 : K) ∉ bothMinus hK t := by norm_num [bothMinus, phase, Even.psi_eq, hz]
    rw [erase_eq_of_notMem h₁] at hm'
    linarith
  · have h₁ : (1 : K) ∈ bothMinus hK t := by simp [bothMinus, phase, Even.psi_eq, hz]
    have hc : (#((bothMinus hK t).erase 1) : ℝ) + 1 = #(bothMinus hK t) := by
      exact_mod_cast card_erase_add_one h₁
    linarith

/-- A complete sum congruent to four modulo eight forces a trace-one parameter. -/
theorem trace_of_kloosterman (hn : 3 ≤ n) {t : K} (ht : t ≠ 0)
    (h : ∃ k : ℤ, 1 + kloosterman hK t = 8*(k : ℝ) + 4) : Gold.tr n t = 1 := by
  obtain ⟨m,hm⟩ := kloosterman_mod_eight hK hn ht
  obtain ⟨k,hk⟩ := h
  refine (Gold.tr_eq_zero_or_one hK t).resolve_left fun hz => ?_
  rw [ite_eq_left hz, add_zero] at hm
  have eq : 8*m = 8*k + 4 := by exact_mod_cast hm.symm.trans hk
  omega

/-- Take the parameter itself as the trace-one word. Its square is the inversion scale. -/
theorem choose_scale (hn : 3 ≤ n) {s : ℝ} (h : OddValue hK s) :
    ∃ e : K, Gold.tr n e = 1 ∧
      |(∑ z, phase hK (e^2) id z * phase hK (e^2) id z⁻¹) - s| ≤ 4 := by
  obtain ⟨t,ht,mod8,bound⟩ := h
  refine ⟨t, trace_of_kloosterman hK hn ht mod8, ?_⟩
  rw [phase_kloosterman hK (pow_ne_zero 2 ht), kloosterman_sq]
  exact bound

end KeyAlternating.CompactOdd
