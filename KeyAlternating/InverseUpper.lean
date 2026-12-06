import KeyAlternating.InversePair
import KeyAlternating.StarEven

/-!
# The inverse map attains the optimum among power maps in even dimension

Let `K` be a field with `N = h ^ 2` elements, `h = 2 ^ m`, and let `I` be the inverse map with
`I 0 = 0`. This file shows that the one-step factor of `I` is at most `((h + 2) / N) ^ 2`. With
`InversePair.lean`, this is the exact one-step factor of `I`, and the minimum over all power maps.

## Main results

* `exists_tr_eq_one`: the trace takes the value 1, for `N = 2 ^ n` with `n ≥ 1`.
* `card_sq_add_eq`: the equation `z ^ 2 + z = c` has 2 solutions if the trace of `c` is 0, and
  none otherwise.
* `ddt_inv`: the difference table of `I` at nonzero `a, b` is
  `2 * [a * b = 1] + 2 * [tr (a * b)⁻¹ = 0]`.
* `inv_starEven`: the inverse map satisfies condition (★ₑ), with `π = I`.
* `inv_contracts`: the one-step factor of `I` is at most `((h + 2) / N) ^ 2`.
* `inv_optimal`: the one-step factor of `I` is the smallest one-step factor among all power
  permutations.

## Notes

With `ψ v = (-1) ^ (tr v)`, the table is `D = J + C + 2 * R` on the nonzero differences, with
`C a b = ψ ((a * b)⁻¹)` and the permutation matrix `R a b = [a * b = 1]`. Additive orthogonality
gives `C * Cᵀ = N * I - J`. This is condition (★ₑ) of `StarEven.lean`, which gives the bound.
-/

open Finset Polynomial

set_option linter.unusedSectionVars false

namespace KeyAlternating.Even

open KeyAlternating.Gold

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-! ### The trace in any dimension -/

/-- The trace takes the value 1, for `N = 2 ^ n` with `n ≥ 1`. The trace is a nonzero polynomial
of degree `2 ^ (n - 1) < N`, so it does not vanish everywhere. -/
lemma exists_tr_eq_one {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) :
    ∃ y : K, tr n y = 1 := by
  by_contra h
  push Not at h
  have hall : ∀ y : K, tr n y = 0 := fun y =>
    (tr_eq_zero_or_one hK y).resolve_right (h y)
  set T : K[X] := ∑ i ∈ range n, X ^ 2 ^ i
  have heval : ∀ y, T.eval y = tr n y := by
    intro y; simp [T, tr, eval_finsetSum]
  have hT : T ≠ 0 := by
    intro h0
    have := congrArg (fun p : K[X] => p.coeff 1) h0
    simp only [T, finsetSum_coeff, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single 0] at this
    · simp at this
    · intro i _ hi
      have : 2 ^ i ≠ 1 := by
        intro h1; exact hi (by simpa using (Nat.pow_eq_one.mp h1).resolve_left (by norm_num))
      simp [Ne.symm this]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)) h0
  have hdeg : T.natDegree ≤ 2 ^ (n - 1) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hi; omega)
  have hcard : Fintype.card K ≤ 2 ^ (n - 1) := by
    calc Fintype.card K = (univ : Finset K).card := Finset.card_univ.symm
      _ ≤ T.roots.toFinset.card := by
          apply Finset.card_le_card
          intro y _
          rw [Multiset.mem_toFinset, mem_roots hT, IsRoot, heval, hall]
      _ ≤ Multiset.card T.roots := Multiset.toFinset_card_le _
      _ ≤ T.natDegree := card_roots' _
      _ ≤ 2 ^ (n - 1) := hdeg
  rw [hK] at hcard
  have : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- The trace is 0 on exactly half of `K`, for `N = 2 ^ n` with `n ≥ 1`. -/
lemma card_ker_tr' {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) :
    2 * #{y : K | tr n y = 0} = Fintype.card K := by
  obtain ⟨y₀, hy₀⟩ := exists_tr_eq_one hK hn
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
    (p := fun y => tr n y = 0)
  have hbij : #{y : K | tr n y = 0} = #{y : K | ¬ tr n y = 0} := by
    refine Finset.card_bij (fun y _ => y + y₀) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [tr_add, hy, hy₀]; simp
    · intro y _ y' _ h; simpa using h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + y₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases tr_eq_zero_or_one hK y with h | h
        · exact absurd h hy
        · rw [tr_add, h, hy₀, add_self]
      · rw [add_assoc, add_self, add_zero]
  rw [Finset.card_univ] at hsplit
  omega

/-- The equation `z ^ 2 + z = c` has 2 solutions if the trace of `c` is 0, and none otherwise. -/
theorem card_sq_add_eq {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) (c : K) :
    #{z : K | z ^ 2 + z = c} = if tr n c = 0 then 2 else 0 := by
  -- The image of `z ↦ z ^ 2 + z` is the kernel of the trace.
  have hrange : univ.image (fun z : K => z ^ 2 ^ 1 + z) = ({y : K | tr n y = 0} : Finset K) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [tr_add, tr_pow_two_pow hK, add_self]
    · have h1 := card_range hK (k := 1) (by simp)
      have h2 := card_ker_tr' hK hn
      omega
  split_ifs with hc
  · have hmem : c ∈ univ.image (fun z : K => z ^ 2 ^ 1 + z) := by
      rw [hrange]; simp [hc]
    obtain ⟨z₀, -, hz₀⟩ := Finset.mem_image.mp hmem
    simp only [pow_one] at hz₀
    have hne : z₀ ≠ z₀ + 1 := by intro h; simp at h
    suffices hset : ({z : K | z ^ 2 + z = c} : Finset K) = {z₀, z₀ + 1} by
      rw [hset, Finset.card_pair hne]
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    constructor
    · intro hz
      have : (z + z₀) * (z + z₀ + 1) = 0 := by
        linear_combination hz + hz₀ + (z * z₀ + c) * h2
      rcases mul_eq_zero.mp this with h | h
      · left; rwa [add_eq_zero_iff_eq'] at h
      · right; rw [add_assoc, add_eq_zero_iff_eq'] at h; rw [h, add_comm]
    · intro h
      rcases h with h | h
      · rw [h]; exact hz₀
      · rw [h]; linear_combination hz₀ + (z₀ + 1) * h2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    have : c ∈ univ.image (fun z : K => z ^ 2 ^ 1 + z) := Finset.mem_image.mpr ⟨z, by simp,
      by simpa using hz⟩
    rw [hrange] at this
    simpa using this

/-! ### The difference table of the inverse map -/

/-- The inverse map with `0 ↦ 0`, as a permutation. -/
def invPerm (K : Type*) [Field K] : Equiv.Perm K := Equiv.inv K

/-- The difference table of the inverse map at nonzero `a, b` is
`2 * [a * b = 1] + 2 * [tr (a * b)⁻¹ = 0]`. -/
theorem ddt_inv {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ddt (invPerm K) a b = (if a * b = 1 then 2 else 0) + (if tr n (a * b)⁻¹ = 0 then 2 else 0) := by
  set E : Finset K := {x | (invPerm K) (x + a) - (invPerm K) x = b}
  have hpair : ({0, a} : Finset K).card = 2 := Finset.card_pair (Ne.symm ha)
  -- The two special inputs `0` and `a` give the output difference `a⁻¹`.
  have hspec : (E ∩ {0, a}).card = if a * b = 1 then 2 else 0 := by
    have h0 : (0 : K) ∈ E ↔ a * b = 1 := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, invPerm, Equiv.inv_apply,
        zero_add, inv_zero, sub_zero]
      constructor
      · intro h; rw [← h]; exact mul_inv_cancel₀ ha
      · intro h; exact (eq_inv_of_mul_eq_one_right h).symm
    have ha' : a ∈ E ↔ a * b = 1 := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, invPerm, Equiv.inv_apply,
        add_self, inv_zero, zero_sub, CharTwo.neg_eq]
      constructor
      · intro h; rw [← h]; exact mul_inv_cancel₀ ha
      · intro h; exact (eq_inv_of_mul_eq_one_right h).symm
    split_ifs with hab
    · rw [Finset.inter_eq_right.mpr (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0.mpr hab
        · exact ha'.mpr hab), hpair]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨hx, rfl | rfl⟩
      · exact hab (h0.mp hx)
      · exact hab (ha'.mp hx)
  -- The other inputs correspond to the solutions of `z ^ 2 + z = (a * b)⁻¹`, by `x = a * z`.
  have hgen : (E \ {0, a}).card = #{z : K | z ^ 2 + z = (a * b)⁻¹} := by
    refine Finset.card_bij (fun x _ => x * a⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or, invPerm, Equiv.inv_apply] at hx
      obtain ⟨hx, hx0, hxa⟩ := hx
      have hxa' : x + a ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hx, CharTwo.sub_eq_add]
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      field_simp
      rw [show x + (x + a) = a by linear_combination x * h2, div_self ha]
    · intro x _ y _ h
      simpa [ha] using h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hz0 : z ≠ 0 := by
        rintro rfl; simp [ha, hb] at hz
      have hz1 : z + 1 ≠ 0 := by
        intro h1
        have : z = 1 := by rwa [add_eq_zero_iff_eq'] at h1
        subst this; simp [add_self, ha, hb] at hz
      refine ⟨a * z, ?_, by field_simp⟩
      simp only [E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or, invPerm, Equiv.inv_apply]
      refine ⟨?_, mul_ne_zero ha hz0, ?_⟩
      · have hden : a * z + a ≠ 0 := by
          rw [show a * z + a = a * (z + 1) by ring]; exact mul_ne_zero ha hz1
        rw [CharTwo.sub_eq_add]
        have : z * (z + 1) = (a * b)⁻¹ := by rw [← hz]; ring
        have h1 : a * z * (z + 1) * b = 1 := by
          rw [show a * z * (z + 1) * b = (a * b) * (z * (z + 1)) by ring, this,
            mul_inv_cancel₀ (mul_ne_zero ha hb)]
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        field_simp
        linear_combination (-1 : K) * h1 + z * h2
      · intro h
        apply hz1
        have : a * (z + 1) = 0 := by rw [mul_add, mul_one, h, add_self]
        exact (mul_eq_zero.mp this).resolve_left ha
  have hsplit : ddt (invPerm K) a b = (E ∩ {0, a}).card + (E \ {0, a}).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]; rfl
  rw [hsplit, hspec, hgen, card_sq_add_eq hK hn]

/-! ### The norm estimate -/

variable [Module (ZMod 2) K]

/-- The additive character `ψ v = (-1) ^ (tr v)`, with values in `ℤ`. -/
noncomputable def psi {n : ℕ} (hK : Fintype.card K = 2 ^ n) (v : K) : ℤ := chi (trForm hK 1 v)

lemma psi_eq {n : ℕ} (hK : Fintype.card K = 2 ^ n) (v : K) :
    psi hK v = if tr n v = 0 then 1 else -1 := by
  simp only [psi, trForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_one]
  split_ifs <;> rfl

lemma psi_add {n : ℕ} (hK : Fintype.card K = 2 ^ n) (u v : K) :
    psi hK (u + v) = psi hK u * psi hK v := by
  simp only [psi, map_add, chi_add]

/-- Additive orthogonality: the sum of `ψ (t * y)` over `y` is `N` for `t = 0`, and 0 otherwise. -/
lemma sum_psi_mul {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) (t : K) :
    ∑ y, psi hK (t * y) = if t = 0 then (Fintype.card K : ℤ) else 0 := by
  set φ : Module.Dual (ZMod 2) K :=
    ((trForm hK 1).comp (AddMonoidHom.mulLeft t)).toZModLinearMap 2
  have hφ : ∀ y, φ y = trForm hK 1 (t * y) := fun y => rfl
  have h := sum_chi φ
  simp only [hφ] at h
  rw [show (∑ y, psi hK (t * y)) = ∑ y, chi (trForm hK 1 (t * y)) from rfl, h]
  by_cases ht : t = 0
  · subst ht
    have : φ = 0 := by
      ext y; rw [hφ, zero_mul, map_zero]; rfl
    simp [this]
  · rw [ite_eq_right ht]
    have : φ ≠ 0 := by
      obtain ⟨y₀, hy₀⟩ := exists_tr_eq_one hK hn
      intro h0
      have := congrArg (fun g : Module.Dual (ZMod 2) K => g (t⁻¹ * y₀)) h0
      simp only [hφ, LinearMap.zero_apply, ← mul_assoc, mul_inv_cancel₀ ht, one_mul] at this
      simp [trForm, hy₀] at this
    simp [this]

/-- The difference table of the inverse map at nonzero `a, b`, with the character `ψ`. -/
lemma ddt_inv_psi {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    (ddt (invPerm K) a b : ℝ) =
      2 * (if a = b⁻¹ then 1 else 0) + 1 + (psi hK (a⁻¹ * b⁻¹) : ℝ) := by
  rw [ddt_inv hK hn ha hb, psi_eq, ← mul_inv]
  have hab : a * b = 1 ↔ a = b⁻¹ := ⟨fun h => eq_inv_of_mul_eq_one_left h,
    fun h => by rw [h, inv_mul_cancel₀ hb]⟩
  push_cast
  rcases tr_eq_zero_or_one hK (a * b)⁻¹ with h2 | h2
  · rw [ite_eq_left h2, ite_eq_left h2]
    by_cases h1 : a = b⁻¹
    · rw [ite_eq_left (hab.mpr h1), ite_eq_left h1]; norm_num
    · rw [ite_eq_right (mt hab.mp h1), ite_eq_right h1]; norm_num
  · have h2' : tr n (a * b)⁻¹ ≠ 0 := by rw [h2]; exact one_ne_zero
    rw [ite_eq_right h2', ite_eq_right h2']
    by_cases h1 : a = b⁻¹
    · rw [ite_eq_left (hab.mpr h1), ite_eq_left h1]; norm_num
    · rw [ite_eq_right (mt hab.mp h1), ite_eq_right h1]; norm_num

/-- In even dimension, the trace of 1 is 0. -/
lemma tr_one_even (m : ℕ) : tr (2 * m) (1 : K) = 0 := by
  simp only [tr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul]

/-- The matrix `H` of condition (★ₑ) for the inverse map, with `π = I`, is `ψ ((a * b)⁻¹)`. -/
lemma hmat_inv {n : ℕ} (hK : Fintype.card K = 2 ^ n) (hn : n ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : hmat (invPerm K) (Equiv.inv K) a b = psi hK (a⁻¹ * b⁻¹) := by
  have h := ddt_inv_psi hK hn ha hb
  have hiff : b = a⁻¹ ↔ a = b⁻¹ := ⟨fun h => by rw [h, inv_inv], fun h => by rw [h, inv_inv]⟩
  have e : (hmat (invPerm K) (Equiv.inv K) a b : ℝ) = (psi hK (a⁻¹ * b⁻¹) : ℝ) := by
    simp only [hmat, Equiv.inv_apply]
    push_cast
    rw [h]
    by_cases h1 : a = b⁻¹
    · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]; ring
    · rw [ite_eq_right (mt hiff.mp h1), ite_eq_right h1]; ring
  exact_mod_cast e

/-- **The inverse map satisfies condition (★ₑ)**, with `π = I`, for `N = 2 ^ (2 * m)`, `m ≥ 1`. -/
theorem inv_starEven {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m)) (hm : 1 ≤ m) :
    StarEven (invPerm K) (Equiv.inv K) := by
  have hn : 2 * m ≠ 0 := by omega
  refine ⟨inv_zero, fun a ha => ?_, fun a a' ha ha' => ?_⟩
  · -- The entry at `b = a⁻¹` is `2 + 2`, because the trace of 1 is 0.
    rw [Equiv.inv_apply, ddt_inv hK hn ha (inv_ne_zero ha), mul_inv_cancel₀ ha, inv_one,
      ite_eq_left rfl, ite_eq_left (tr_one_even m)]
  · -- Additive orthogonality, with the term at `b = 0` removed.
    have hfull : ∑ b, psi hK ((a⁻¹ + a'⁻¹) * b⁻¹) =
        (Fintype.card K : ℤ) * (if a = a' then 1 else 0) := by
      have h := sum_psi_mul hK hn (a⁻¹ + a'⁻¹)
      rw [← Equiv.sum_comp (Equiv.inv K)] at h
      simp only [Equiv.inv_apply] at h
      have hiff : a⁻¹ + a'⁻¹ = 0 ↔ a = a' := by rw [add_eq_zero_iff_eq', inv_inj]
      rw [h]
      by_cases hx : a = a'
      · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx, mul_one]
      · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx, mul_zero]
    have hterm : ∀ b ∈ univ.erase (0 : K), hmat (invPerm K) (Equiv.inv K) a b *
        hmat (invPerm K) (Equiv.inv K) a' b = psi hK ((a⁻¹ + a'⁻¹) * b⁻¹) := by
      intro b hb
      have hb0 := Finset.ne_of_mem_erase hb
      rw [hmat_inv hK hn ha hb0, hmat_inv hK hn ha' hb0, add_mul, psi_add]
    rw [Finset.sum_congr rfl hterm, ← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp [psi_eq, tr_zero]

/-- **Upper bound.** For `N = 2 ^ (2 * m)` with `m ≥ 1`, the one-step factor of the inverse map is
at most `((2 ^ m + 2) / N) ^ 2`. This is `StarEven.contracts` with `√N = 2 ^ m`. -/
theorem inv_contracts {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m)) (hm : 1 ≤ m) :
    Contracts (invPerm K) ((((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2) := by
  have h := (inv_starEven hK hm).contracts
  have hs : Real.sqrt (Fintype.card K : ℝ) = 2 ^ m := by
    rw [hK, Nat.cast_pow, pow_mul', Nat.cast_ofNat, Real.sqrt_sq (by positivity)]
  rwa [hs] at h

/-- **The inverse map is optimal among power maps.** For `N = 2 ^ (2 * m)` with `m ≥ 1`, the
one-step factor of the inverse map is exactly `((2 ^ m + 2) / N) ^ 2`. Each power permutation has
a one-step factor of at least this value. -/
theorem inv_optimal {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m)) (hm : 1 ≤ m) :
    Contracts (invPerm K) ((((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2) ∧
    (∀ c, Contracts (invPerm K) c → (((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2 ≤ c) ∧
    (∀ (P : Equiv.Perm K) (d : ℕ), (∀ x, P x = x ^ d) →
      ∀ c, Contracts P c → (((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2 ≤ c) :=
  ⟨inv_contracts hK hm,
    fun c hc => frob_bound hK hm (invPerm K)
      (fun x => by simp [invPerm, inv_pow]) hc,
    fun P d hd c hc => pow_bound hK hm P hd hc⟩

end KeyAlternating.Even

namespace KeyAlternating.Even

/-! ### The field `GaloisField 2 (2 * m)` -/

attribute [local instance] Fintype.ofFinite Classical.decEq

/-- For `m ≥ 1`, the inverse map of `GaloisField 2 (2 * m)` has the one-step factor
`((2 ^ m + 2) / N) ^ 2`, and no power permutation has a smaller one. -/
theorem inv_optimal_galoisField {m : ℕ} (hm : 1 ≤ m) :
    let K := GaloisField 2 (2 * m)
    Contracts (invPerm K) ((((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2) ∧
    (∀ c, Contracts (invPerm K) c → (((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2 ≤ c) ∧
    (∀ (P : Equiv.Perm K) (d : ℕ), (∀ x, P x = x ^ d) →
      ∀ c, Contracts P c → (((2 : ℝ) ^ m + 2) / (Fintype.card K : ℝ)) ^ 2 ≤ c) :=
  inv_optimal (Gold.card_galoisField (by omega)) hm

end KeyAlternating.Even
