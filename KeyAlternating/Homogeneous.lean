import KeyAlternating.PoweredNorm
import KeyAlternating.Multiplier
import KeyAlternating.SupportTV

/-!
# The homogeneous two-word permutation

The first word recovers the input's second word. In particular a horizontal
difference becomes vertical with certainty. This determines the one-step norm
and gives a lower bound on the distance from every horizontal start.
-/

open Finset

namespace KeyAlternating.Homogeneous

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (f : Equiv.Perm K) (hf : f 0 = 0) {κ : K} (hκ : κ ≠ 0) (c : K)

/-- The two-word construction for any permutation fixing zero. -/
noncomputable def perm : Equiv.Perm (K × K) :=
  Equiv.ofBijective (fun z : K × K =>
    (κ * f z.2, if z.2 = 0 then f z.1 else z.1 * (f z.2 / z.2) + c * f z.2))
    (Function.Injective.bijective_of_finite (by
      rintro ⟨x, y⟩ ⟨u, v⟩ h
      have hy : y = v := f.injective (mul_left_cancel₀ hκ (congrArg Prod.fst h))
      subst v
      have hi := congrArg Prod.snd h
      refine Prod.ext ?_ rfl
      by_cases hz : y = 0
      · simpa [hz] using hi
      have hfy : f y ≠ 0 := hf ▸ f.injective.ne hz
      simp only [hz, ite_false, add_left_inj] at hi
      exact mul_right_cancel₀ (div_ne_zero hfy hz) hi))

/-- For a power permutation the formula separates the two cases of the second word. -/
theorem power_apply {d : ℤ} (hp : ∀ x, f x = x ^ d) (x y : K) :
    perm f hf hκ c (x,y) =
      if y = 0 then (0,x^d) else (κ*y^d,x*y^(d-1) + c*y^d) := by
  by_cases hy : y = 0
  · simp [perm, hy, hf, hp x]
  simp [perm, hy, hp, zpow_sub₀ hy]

/-- Homogeneity of the two-word rule, including the exceptional line. -/
theorem scale (hm : ∀ t x, f (t*x) = f t * f x) (t x y : K) :
    perm f hf hκ c (t*x,t*y) = f t • perm f hf hκ c (x,y) := by
  by_cases ht : t = 0
  · simp [perm, ht, hf]
  by_cases hy : y = 0
  · simp [perm, hy, hf, hm]
  simp only [perm, Equiv.ofBijective_apply, hm, ite_eq_right (mul_ne_zero ht hy), ite_eq_right hy,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · ring
  · field_simp

/-- Scaling the input by t scales the output by its d-th power. -/
theorem power_scale {d : ℤ} (hp : ∀ x, f x = x ^ d) (t x y : K) :
    perm f hf hκ c (t*x,t*y) = t^d • perm f hf hκ c (x,y) := by
  rw [← hp t]
  exact scale f hf hκ c (by simp [hp, mul_zpow]) t x y

/-- The output difference is vertical exactly when the input difference is horizontal. -/
theorem vertical_iff (z a : K × K) :
    (perm f hf hκ c (z+a) - perm f hf hκ c z).1 = 0 ↔ a.2 = 0 := by
  change κ * f (z.2 + a.2) - κ * f z.2 = 0 ↔ _
  rw [sub_eq_zero, mul_right_inj' hκ, f.apply_eq_iff_eq, add_eq_left]

private def vertical (K : Type*) [Field K] [DecidableEq K] [Fintype K] : Finset (K × K) :=
  ({0} : Finset K) ×ˢ univ.erase 0

private lemma mem_vertical {a : K × K} (ha : a ≠ 0) (hy : a.2 = 0) (z : K × K) :
    perm f hf hκ c (z+a) - perm f hf hκ c z ∈ vertical K := by
  have h := (vertical_iff f hf hκ c z a).mpr hy
  simp only [vertical, mem_product, mem_singleton, mem_erase, mem_univ, and_true]
  refine ⟨h, fun e => ?_⟩
  have hz := sub_eq_zero.mp (Prod.ext h e : perm f hf hκ c (z+a) - perm f hf hκ c z = 0)
  exact ha (add_eq_left.mp ((perm f hf hκ c).injective hz))

variable [Module (ZMod 2) K]
local notation "P" => (perm f hf hκ c)
local notation "q" => (Fintype.card K : ℝ)

/-- The horizontal and vertical directions are equally large nontrivial events. -/
theorem norm_one : poweredNorm P 1 = 1 := by
  refine le_antisymm ((poweredNorm_one P).mpr ⟨by norm_num, by simpa using contracts_one P⟩) ?_
  obtain ⟨hn, hc⟩ := (poweredNorm_one P).mp le_rfl
  let U : Finset (K × K) := (univ.erase 0) ×ˢ ({0} : Finset K)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hu : U.card = Fintype.card K - 1 := by simp [U]
  have card : #(vertical K) = U.card := by simp [vertical, U]
  have mass : ∀ a ∈ U, ∑ b ∈ vertical K, kernel P a b = 1 := by
    intro a ha
    simp only [U, mem_product, mem_erase, mem_univ, and_true, mem_singleton] at ha
    have ha0 : a ≠ 0 := fun e => ha.1 (congrArg Prod.fst e)
    have support := mem_vertical f hf hκ c ha0 ha.2
    have h := sum_law_mul (fun z => P (z + a) - P z) (fun b => if b ∈ vertical K then 1 else 0)
    simp only [support, ite_true, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter,
      sum_const, card_univ, nsmul_eq_mul, mul_one, div_self (KeyAlternating.card_pos
        (G := K × K)).ne'] at h
    exact h
  have h := rect_le P Fintype.one_lt_card U (vertical K)
    (by simp [U]; rfl) (by simp [vertical]; rfl) hc
  rw [sum_congr rfl mass, sum_const, nsmul_eq_mul, mul_one, card, ← sq, mul_assoc, ← sq] at h
  have hp : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have hl : (U.card : ℝ) < Fintype.card (K × K) - 1 := by
    rw [lt_sub_iff_add_lt]
    exact_mod_cast (show U.card + 1 < Fintype.card (K × K) by
      rw [hu, Nat.sub_add_cancel (by omega), Fintype.card_prod]
      exact lt_mul_self hq)
  have pos : 0 < (U.card : ℝ) - (U.card : ℝ) ^ 2 / (Fintype.card (K × K) - 1) := by
    rw [sub_pos, div_lt_iff₀ (by linarith), sq]
    exact mul_lt_mul_of_pos_left hl hp
  apply le_of_sq_le_sq _ hn
  rw [one_pow]
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) (sq_pos_of_pos pos)

/-- Starting in any horizontal direction, the row has at most q−1 supported outputs. -/
theorem tv_one_lower {a : K × K} (ha : a ≠ 0) (hy : a.2 = 0) :
    q / (q+1) ≤ tv (diffLaw P 1 a) (unifNZ (K × K)) := by
  have sub : rowSupport P a ⊆ vertical K := by
    intro b hb
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_filter.mp hb).2
    rw [← (mem_filter.mp hz).2]
    exact mem_vertical f hf hκ c ha hy z
  have hq : 1 < q := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have size : (#(rowSupport P a) : ℝ) ≤ q - 1 := by
    have h : #(rowSupport P a) ≤ Fintype.card K - 1 := by
      simpa [vertical] using card_le_card sub
    rw [le_sub_iff_add_le]
    have hK : 1 < Fintype.card K := Fintype.one_lt_card
    exact_mod_cast (show #(rowSupport P a) + 1 ≤ Fintype.card K by omega)
  rw [tv_one_eq_support P ha, Fintype.card_prod, Nat.cast_mul]
  have pos : 0 < q*q - 1 := by nlinarith
  calc
    _ = 1 - (q-1)/(q*q-1) := by
      rw [show q*q-1 = (q-1)*(q+1) by ring, ← div_div,
        div_self (sub_ne_zero.mpr hq.ne')]
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right size pos.le) _

/-- A horizontal input difference witnesses the lower bound on the worst error. -/
theorem worst_one_lower : q / (q+1) ≤ worst P 1 := by
  have ha : ((1,0) : K × K) ≠ 0 := by simp [Prod.mk_eq_zero]
  exact (tv_one_lower f hf hκ c ha rfl).trans (tv_le_worst P 1 ha)

end KeyAlternating.Homogeneous
