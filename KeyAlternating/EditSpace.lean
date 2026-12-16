import KeyAlternating.FixEdits

/-!
# The subspace used to edit inversion

In dimension n choose a binary subspace of dimension 1 + ⌈n/2⌉.
Doubling the dimension avoids a parity split in the size estimates.
-/

open Finset

namespace KeyAlternating

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
local notation "N" => (Fintype.card V : ℝ)

/-- Find a subspace of the required size and a nonzero translation preserving it. -/
theorem edit_space {n : ℕ} (hV : Fintype.card V = 2^n) (hn : 3 ≤ n) :
    ∃ W : Finset V, 2*Real.sqrt N ≤ #W ∧ (#W : ℝ) ≤ 3*Real.sqrt N ∧
      ∃ a : V, a ≠ 0 ∧ ∀ x ∈ W, x + a ∈ W := by
  classical
  let d := 1 + (n+1)/2
  have dim : Module.finrank (ZMod 2) V = n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at hV
    exact Nat.pow_right_injective (by decide : 1 < 2) hV
  obtain ⟨v,li⟩ := exists_linearIndependent_of_le_finrank
    (show d ≤ Module.finrank (ZMod 2) V by rw [dim]; unfold d; omega)
  let U := Submodule.span (ZMod 2) (Set.range v)
  let W := (U : Set V).toFinset
  have size : #W = 2^d := by
    have h : #W = Fintype.card U := Set.toFinset_card _
    rw [h,Module.card_fintype (Module.Basis.span li),ZMod.card,Fintype.card_fin]
  have lo : 4 * Fintype.card V ≤ #W ^ 2 := by
    rw [size,hV,← pow_mul,mul_comm,show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold d; omega)
  have hi : #W ^ 2 ≤ 8 * Fintype.card V := by
    rw [size,hV,← pow_mul,mul_comm 8,show (8:ℕ) = 2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold d; omega)
  have l : 4*N ≤ (#W : ℝ)^2 := by exact_mod_cast lo
  have h : (#W : ℝ)^2 ≤ 8*N := by exact_mod_cast hi
  have s := Real.sq_sqrt (show 0 ≤ N by positivity)
  refine ⟨W,le_of_sq_le_sq ?_ (by positivity),le_of_sq_le_sq ?_ (by positivity),?_⟩
  · nlinarith
  · nlinarith [show 0 ≤ N by positivity]
  have big : 1 < #W := by rw [size]; exact one_lt_pow₀ (by decide) (by unfold d; omega)
  obtain ⟨a,ha,ne⟩ : ∃ a ∈ W, a ≠ (0:V) := by
    by_contra! h
    exact big.not_ge (card_le_one.mpr (fun x hx y hy => (h x hx).trans (h y hy).symm))
  refine ⟨a,ne,fun x hx => ?_⟩
  simp only [W,Set.mem_toFinset,SetLike.mem_coe] at ha hx ⊢
  exact U.add_mem hx ha

end KeyAlternating
