import KeyAlternating.Decay
import KeyAlternating.PowerRate

/-!
# Bounds along a difference chain
-/

namespace KeyAlternating.Fast

variable {E : Type*} [NormedAddCommGroup E] {M : E → E} {m : ℕ}
  {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
  {r s C D q : ℝ}

/-- A bound on the size at entry for each start and on the error at each step. -/
def Tracks (P : Equiv.Perm V) (M : E → E) (C D r s : ℝ) (l : ℕ) : Prop :=
  ∀ a, a ≠ 0 → ∃ u z, Estimates M C (1/s) u z ∧ u 0 ≤ D * s ^ (l+2) ∧
    ∀ i : ℕ, tv (diffLaw P (i+1) a) (unifNZ V) * r ^ (i+1) ≤ u i

end KeyAlternating.Fast
