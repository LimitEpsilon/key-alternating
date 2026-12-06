# Glossary

One term for each concept. The comments, the README and the notes use each term with this
meaning only. A name in backticks is a code name, not a term.

## The cipher

**group**: the finite abelian group `G` of the blocks, with `N = |G|`. The main case is `𝔽₂ⁿ`, where addition is XOR.

**public permutation**: the fixed, known permutation `P` of the group. (Do not write: S-box, round function.)

**round key**: one uniform element of the group, independent of the other round keys.

**round**: the map `y ↦ P (k + y)` for a round key `k`.

**cipher**: the composition of `r` rounds with independent round keys (`cipher P r K`).

**difference**: the element `x' - x` for two blocks `x` and `x'`. An input difference goes into a round, and an output difference comes out of it.

**difference table**: the table `ddt P a b`, the number of `u` with `P (u + a) - P u = b`. (Do not write: DDT, except in a formula.)

**kernel**: the probability that one round takes the difference `a` to the difference `b`, that is `ddt P a b / N`.

**difference chain**: the Markov chain on differences with this kernel.

## Distributions

**distribution**: a function from a finite type to the reals that is nonnegative and has sum 1.

**law**: the distribution of a function when its argument is uniform (`law`).

**uniform pair distribution**: the uniform distribution on pairs of distinct blocks (`unifPair`). It is the law of `(π x, π x')` for a uniform random permutation `π`.

**uniform difference distribution**: the uniform distribution on nonzero differences (`unifNZ`).

**statistical distance**: half of the sum of the absolute differences of two distributions (`tv`). (Do not write: total variation distance, TV.)

**pairwise independent with error ε**: take two distinct inputs. The statistical distance between the law of their outputs and the uniform pair distribution is at most ε.

**collision probability**: the sum of the squares of a distribution (`coll`).

**excess**: the value `(N - 1) · coll μ - 1` for a distribution `μ` on nonzero differences. It is 0 exactly for the uniform difference distribution.

## Conditions on the public permutation

**Gram matrix**: the matrix `M Mᵀ` of the kernel `M`, on nonzero differences.

**condition (★)**: for all nonzero `a` and `a'`, the sum over `c` of `ddt P a c · ddt P a' c` is at most `N · (1 + [a = a'])` (`Star`). Equivalently, the Gram matrix is `(I + J) / N`.

**deviation Δ**: the integer matrix `G - N · (I + J)` on the nonzero differences, with `G = D · Dᵀ` (`delta`). Condition (★) says `Δ = 0`. Its rows have sum 0, and `N² σ² = N + λ`, where `λ` is the largest eigenvalue of `Δ` on vectors with sum 0.

**anti-diagonal**: the set of pairs `(a, a')` of nonzero differences with `a + a' = c`, for a fixed `c ≠ 0` (`antidiag`).

**slow direction**: a vector with sum 0 that one step shrinks less than condition (★) does. The bound `Λ` on the quadratic form of `Δ` measures it.

**fast direction**: a vector with sum 0 that one step shrinks more than condition (★) does. The bound `μ` on the negative quadratic form of `Δ` measures it.

**condition (★ₑ)**: for a permutation `π` of the differences with `π 0 = 0`, each nonzero row of the difference table has the entry 4 at `π a`, and the matrix `H = D - J - 2R` satisfies `H · Hᵀ = N · I - J` on the nonzero differences (`StarEven`). Here `R` is the permutation matrix of `π`.

**block**: the inputs `Q(F')` of an affine plane `F'` of output values, with `Q = P⁻¹`. The blocks form a Steiner quadruple system: each 3 inputs lie in exactly one block.

**pairing**: one of the three ways to split a block into two pairs. A pairing gives two input differences `a, a'` with `a + a'` equal to the sum of the block (`sol`, `rot`).

**twist matrix T**: under condition (★ₑ), the matrix `(H(a, π a') + H(a', π a)) / 2` on the nonzero differences (`twistM`, shifted by `J / (N - 1)`). Its quadratic form is the cross term of the exact formula, and `N² σ² = N + 4 + 4λ`, where `λ` is its largest eigenvalue on vectors with sum 0.

**twist number τ**: the sum of `H(a, π a') · H(a', π a)` over the nonzero `a, a'` (`twist`). It is a signed count of closed walks of length 2.

**ladder**: the family of trace inequalities `tr((T + √N) Zᴴ (γ - T) Z) ≥ 0` for a matrix `Z` (`ladder`). A rung is one choice of `Z`.

**base point**: an input `c`, used through the translate `P_c(x) = P(x + c) + P(c)`. The translate has the same difference table. Its defect `Π_c` marks the solutions `x ∈ {c, c + a}`.

**nonlinearity graph**: for a base point `c`, the multigraph `G_c` on the nonzero differences that has the edge `d_i — d_j + d_k` for each block `{c, c + d₁, c + d₂, c + d₃}` through `c`. It is `(N - 2)`-regular, and on vectors with sum 0 it equals the symmetric part of `(D - 2Π_c - J)·Π_cᵀ`.

**APN**: each entry of the difference table at a nonzero input difference is 0 or 2.

**crooked**: APN, and for each nonzero `a` the set of output differences is the complement of a linear hyperplane.

**spectral uniformity**: the third singular value of the difference table on all differences. It is the largest singular value on the nonzero differences that is orthogonal to the constant vector.

## Rates

**one-step factor**: the smallest `c` such that one step of the difference chain multiplies the squared two-norm of each vector with sum 0 by `c` or less (`Contracts`). It is `σ(P)²`, where `N·σ(P)` is the spectral uniformity of Beyne, Leander and Schütt. (Do not write: contraction rate.)

**decay rate**: the limit `ρ(P)` of the `r`-th root of the worst error after `r` steps. It is the spectral radius of the kernel on the vectors with sum 0, and `ρ(P) ≤ σ(P)`.

**rounding bound**: a lower bound on the error that comes from the fact that each probability is a multiple of `1/Nʳ`.

