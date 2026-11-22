import Mathlib

/-!
# Definitions for key-alternating ciphers

This file defines the cipher, its difference chain and the distributions that the bounds compare.
The other files use these definitions. The group `G` is any finite abelian group, and `N` is its
size. The main case is `𝔽₂ⁿ`, where addition is XOR.

## Main definitions

* `law`: the distribution of a function when its argument is uniform.
* `tv`: the statistical distance between two distributions.
* `coll`: the collision probability of a distribution.
* `cipher`: the cipher with `r` rounds, a public permutation and round keys.
* `ddt`: the difference table of a permutation.
* `kernel`: the kernel of the difference chain.
* `diffLaw`: the distribution of the difference chain after `r` steps.
* `unifNZ`: the uniform difference distribution.
* `unifPair`: the uniform pair distribution.
* `Star`: condition (★) on the public permutation.
-/

open Finset

namespace KeyAlternating

section Law

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

/-- The law of `f`, that is the distribution of `f ω` for a uniform `ω` in `Ω`. -/
noncomputable def law (f : Ω → α) (a : α) : ℝ :=
  (∑ ω, if f ω = a then (1 : ℝ) else 0) / Fintype.card Ω

/-- The statistical distance between two distributions on a finite type. -/
noncomputable def tv [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ a, |p a - q a|

/-- The collision probability of a distribution, that is the sum of its squares. -/
noncomputable def coll [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a, μ a ^ 2

end Law

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The cipher with `r` rounds, the public permutation `P` and the round keys `K`.
Round `i` adds the round key `K i` to the block and then applies `P`. -/
def cipher (P : Equiv.Perm G) : (r : ℕ) → (Fin r → G) → G → G
  | 0, _, x => x
  | r + 1, K, x => P (K (Fin.last r) + cipher P r (Fin.init K) x)

/-- The difference table of `P`: the number of `u` with `P (u + a) - P u = b`. -/
def ddt (P : Equiv.Perm G) (a b : G) : ℕ :=
  #{u | P (u + a) - P u = b}

/-- The kernel of the difference chain. It is the probability that one round takes the
difference `a` to the difference `b`. Its value is `ddt P a b / N` (`kernel_eq`). -/
noncomputable def kernel (P : Equiv.Perm G) (a b : G) : ℝ :=
  law (fun u : G => P (u + a) - P u) b

/-- The distribution of the difference chain after `r` steps from the difference `a`. -/
noncomputable def diffLaw (P : Equiv.Perm G) : ℕ → G → G → ℝ
  | 0, a, b => if a = b then 1 else 0
  | r + 1, a, b => ∑ c, diffLaw P r a c * kernel P c b

variable (G) in
/-- The uniform difference distribution, that is the uniform distribution on nonzero elements. -/
noncomputable def unifNZ (b : G) : ℝ :=
  if b = 0 then 0 else 1 / ((Fintype.card G : ℝ) - 1)

variable (G) in
/-- The uniform pair distribution, that is the uniform distribution on pairs of distinct
elements. It is the law of `(π x, π x')` for a uniform random permutation `π` and `x ≠ x'`
(`law_randomPerm_pair`). -/
noncomputable def unifPair (p : G × G) : ℝ :=
  if p.1 = p.2 then 0 else 1 / ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))

/-- Condition (★) on the public permutation. For all nonzero `a` and `a'`, the sum over `c` of
`ddt P a c * ddt P a' c` is at most `N` times `2` if `a = a'`, and `N` otherwise.
The condition says that the Gram matrix of the kernel is `(I + J) / N`.
Its diagonal part says that `P` is APN.
The condition uses natural numbers, so `decide` can check it for a given `P`. -/
def Star (P : Equiv.Perm G) : Prop :=
  ∀ a a' : G, a ≠ 0 → a' ≠ 0 →
    ∑ c, ddt P a c * ddt P a' c ≤ Fintype.card G * (if a = a' then 2 else 1)

instance (P : Equiv.Perm G) : Decidable (Star P) := by
  unfold Star; infer_instance

end KeyAlternating
