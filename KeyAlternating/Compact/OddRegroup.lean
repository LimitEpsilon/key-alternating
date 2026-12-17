import KeyAlternating.Compact.OddSums
import KeyAlternating.Compact.OddRequests

/-!
# Recovering the eight bit estimates

Signed combinations of the four cells give the Walsh sums. Each of the
two edge partitions gives a sum and a difference, with the sign reversed
for the partition indexed by the negative input product.
-/

open Finset

namespace KeyAlternating.CompactOdd

open Fast

private lemma weighted {s : ℝ} {J : Type} [Fintype J] [DecidableEq J] (w f : J → ℝ) (j₀ : J)
    (hw : ∀ j, |w j| = 1) (h₀ : w j₀ = 1)
    (hf : ∀ j, |f j - (if j=j₀ then s else 0)| ≤ 8) :
    |(∑ j, w j * f j) - s| ≤ (Fintype.card J:ℝ)*8 := by
  have pt (j : J) : |w j * (f j - (if j=j₀ then s else 0))| ≤ 8 := by
    rw [abs_mul, hw, one_mul]
    exact hf j
  have h := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun j _ => pt j)
  simpa [mul_sub,sum_sub_distrib,mul_ite,h₀] using h

variable {K : Type*} [Field K] [Fintype K]

/-- The four amplitudes and four edge sums that use the added bit. -/
structure GoodSums (X T : K → ℝ) (s : ℝ) : Prop where
  plain : |(∑ z, T z) - s| ≤ 32
  left : |(∑ z, X z * T z) - s| ≤ 32
  right : |(∑ z, X z⁻¹ * T z) - s| ≤ 32
  both : |(∑ z, X z * X z⁻¹ * T z) - s| ≤ 32
  out : |(∑ z, T z * T (z+1)) - s| ≤ 32
  out_signed : |(∑ z, (X z⁻¹ * T z) * (X (z+1)⁻¹ * T (z+1))) - s| ≤ 32
  back : |(∑ z, T z * T (partner K z)) - s/2| ≤ 32
  back_signed : |(∑ z, (X z * T z) * (X (partner K z) * T (partner K z))) + s/2| ≤ 32

variable {X T : K → ℝ} {s : ℝ}

private lemma combine_cells (hx : Sign X)
    (hc : ∀ i j, |cellSum X T i j - cellGoal s i j| ≤ 8)
    (w : ℝ → ℝ → ℝ) (hw : ∀ a b, |a| = 1 → |b| = 1 → |w a b| = 1) (h₀ : w 1 1 = 1) :
    |(∑ z, w (X z) (X z⁻¹) * T z) - s| ≤ 32 := by
  let W := fun ix : Bool × Bool => w (pm ix.1) (pm ix.2)
  have u := weighted (s := s) W (fun ix => cellSum X T ix.1 ix.2) (false,false)
    (fun _ => hw _ _ (pm_abs _) (pm_abs _)) h₀ (by
      rintro ⟨i,j⟩
      simpa only [Prod.mk.injEq, cellGoal] using hc i j)
  have eq (z : K) : (∑ ix : Bool × Bool, W ix *
      (if X z = pm ix.1 ∧ X z⁻¹ = pm ix.2 then T z else 0)) = w (X z) (X z⁻¹) * T z := by
    obtain ⟨a,ha⟩ := pm_cases (hx z)
    obtain ⟨b,hb⟩ := pm_cases (hx z⁻¹)
    rw [sum_eq_single (a,b)]
    · simp [W,ha,hb]
    · rintro ⟨i,j⟩ _ hij
      have ne : ¬(a=i ∧ b=j) := by rintro ⟨rfl,rfl⟩; contradiction
      simp [← ha, ← hb, pm_eq, ne]
    · simp
  simp only [cellSum, mul_sum] at u
  rw [sum_comm] at u
  simp only [eq] at u
  norm_num at u
  exact u

omit [Field K] in
private lemma combine_edges (A B : K → ℝ) (ha : Sign A)
    (h : ∀ i, |(∑ z, if A z = pm i then B z else 0) - edgeGoal s i| ≤ 8) :
    |(∑ z, B z) - s| ≤ 32 ∧ |(∑ z, A z * B z) - s| ≤ 32 := by
  let C := fun (i : Bool) z => if A z = pm i then B z else 0
  have eq (z : K) : B z = C false z + C true z ∧ A z * B z = C false z - C true z := by
    obtain ⟨i,hi⟩ := pm_cases (ha z)
    cases i <;> norm_num [C, ← hi, pm]
  have plus : (∑ z, B z) = ∑ z, C false z + ∑ z, C true z := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => (eq z).1
  have minus : (∑ z, A z * B z) = ∑ z, C false z - ∑ z, C true z := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun z _ => (eq z).2
  have pos : |(∑ z, C false z) - s| ≤ 8 := h false
  have neg : |(∑ z, C true z) - 0| ≤ 8 := h true
  rw [plus, minus]
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp pos, abs_le.mp neg]

/-- Group errors of at most eight give individual errors of at most 32. -/
theorem regroup (hx : Sign X)
    (hc : ∀ i j, |cellSum X T i j - cellGoal s i j| ≤ 8)
    (ho : ∀ i, |outSum X T i - edgeGoal s i| ≤ 8)
    (hb : ∀ j, |inSum X T j - edgeGoal (s/2) j| ≤ 8) :
    GoodSums X T s := by
  have fo := combine_edges (s := s) (fun z => X z⁻¹ * X (z+1)⁻¹)
    (fun z => T z * T (z+1)) (by intro z; simp [abs_mul, hx _]) ho
  have bi := combine_edges (s := s/2) (fun z => -(X z * X (partner K z)))
    (fun z => T z * T (partner K z)) (by intro z; simp [abs_mul, hx _]) hb
  refine ⟨?_, ?_, ?_, ?_, fo.1, ?_, bi.1, ?_⟩
  · simpa only [one_mul] using combine_cells hx hc (fun _ _ => 1)
      (by intros; norm_num) rfl
  · exact combine_cells hx hc (fun a _ => a) (fun _ _ ha _ => ha) rfl
  · exact combine_cells hx hc (fun _ b => b) (fun _ _ _ hb => hb) rfl
  · exact combine_cells hx hc (· * ·) (by intros a b ha hb; rw [abs_mul,ha,hb,one_mul]) (one_mul _)
  · have eq (z : K) : (X z⁻¹ * T z) * (X (z+1)⁻¹ * T (z+1)) =
        (X z⁻¹ * X (z+1)⁻¹) * (T z * T (z+1)) := by ring
    simp_rw [eq]
    exact fo.2
  · have eq (z : K) : (X z * T z) * (X (partner K z) * T (partner K z)) =
        -(-(X z * X (partner K z)) * (T z * T (partner K z))) := by ring
    simp_rw [eq]
    rw [sum_neg_distrib, neg_add_eq_sub, abs_sub_comm]
    exact bi.2

end KeyAlternating.CompactOdd
