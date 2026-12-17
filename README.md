# key-alternating

This repository studies Problem 4 of `projects.pdf`: when is a key-alternating cipher almost
pairwise independent? It contains a Lean 4 library with Mathlib, and notes with the proofs.

## The question

A key-alternating cipher on a finite group `G` has a public permutation `P` and `r` independent,
uniform round keys. Each round adds a round key and then applies `P`. The cipher is pairwise
independent with error `ε` when the following holds for each two distinct inputs. The two
outputs are within statistical distance `ε` of the outputs of a uniform random permutation.

The method is the difference chain. The difference of two blocks changes from one round to the
next as a Markov chain. Its kernel is the difference table of `P`, divided by `N = |G|`.

## Compact permutations and finite rounds

The [three-page proof](docs/three-pages.pdf) gives the construction, the bound for every
round count and the examples showing why fewer rounds fail. The
[full paper](docs/main.pdf) gives a second proof using Walsh coordinates.
Write $N=2^n$ for the number of blocks. The error is the maximum statistical distance
over distinct input pairs from the output of a uniform random permutation.

| Width | First round with vanishing error | Error at that round | Error one round earlier |
|---|---:|---:|---:|
| Even | 3 | $O(N^{-1/12})$ | At least $1-(\sqrt N-1)/(N-1)$ |
| Odd | 4 | $O(N^{-1/3})$ | At least $1-N/(4(N-1))$ |

These estimates hold for all sufficiently large widths, with the same public
permutation at every round count. The thresholds are asymptotic. They do not
certify a particular practical width.

The two words are a data word and a tag. An odd width also needs a bit. The tag
uses inversion and the bit uses eight signed cutoffs. One further cutoff for the tag
avoids the external character sum theorem. Either version uses $O(n)$ stored bits.
Evaluation and inversion take polynomial time. Searching for parameters can take
exponential time.

| Lean entry point | Result |
|---|---|
| [`CompactWidths.eventually_both`](KeyAlternating/Compact/Widths.lean) | Unconditional choice of coefficients and cutoffs for both parities, with one constant for the decay and all-step bounds |
| [`CompactWidths.finite_rounds`](KeyAlternating/Compact/FiniteRounds.lean) | Full-round pair error bounds and matching round counts |
| [`CompactMultiplier.odd_worst_two`](KeyAlternating/Compact/Obstruction.lean) | The odd-width three-round obstruction, for any final linear map |
| [`switch_local` and `bit_local`](KeyAlternating/Compact/LocalEvaluation.lean) | Evaluation using a six-word orbit and the eight fixed bit tests |
| [`even_of_kloosterman`](KeyAlternating/Compact/FastEven.lean) and [`odd_of_kloosterman`](KeyAlternating/Compact/FastOdd.lean) | The shorter version conditional on [one Kloosterman value](KeyAlternating/Compact/Kloosterman.lean) |

The formalization proves the needed trace congruence and uses a separate elementary
argument for unconditional existence. The time and bit complexity estimates are in
the paper. The proofs below also remain available for the earlier construction.

## The fast mixing theorem

The [paper](docs/main.pdf) and its [source](docs/main.tex) give the construction for
all sufficiently large widths. The formalization chooses the tag permutation, the extra
bit in odd dimension, the data map and the offset. The choice at each width is independent
of the input pair and round count.

Start with [`Fast.fast_mixing`](KeyAlternating/AllWidths.lean). One constant works for
both parities. At each sufficiently large bit width the same public permutation satisfies
the decay rate bound in terms of the block count, the statistical distance bound at
every positive step, and the comparisons below.

| Lean entry point | Result |
|---|---|
| [`Fast.odd_tags`](KeyAlternating/FastOdd.lean) | All eleven sign estimates and the excluded gap, with a bound on the number of changed sites |
| [`Fast.eventually_even`](KeyAlternating/EvenWidths.lean) and [`Fast.eventually_odd`](KeyAlternating/OddWidths.lean) | The permutation formula, a one-step norm of one, a decay rate bound and a bound on statistical distance at every positive step |
| [`Fast.field_even` and `Fast.field_odd`](KeyAlternating/FieldWidths.lean) | Comparisons on a common field, with minimization quantified over the relevant class of permutations |
| [`Fast.rounds_even` and `Fast.rounds_odd`](KeyAlternating/RoundComparison.lean) | The worst pair beats the best pair for each minimizing power from round 26 in even dimension, and for each unrestricted minimizer from round 47 in odd dimension |

Here `poweredNorm P k` is the Euclidean operator norm after `k` difference steps,
`worst P k` is the largest statistical distance over nonzero starts, and `rate P` is the
decay rate. The [norm comparison](KeyAlternating/NormRate.lean) shows that
the two sequences have the same limiting root. One difference step corresponds to two
cipher rounds, and in general step `k` corresponds to round `k + 1`.

## Companion results

The library also covers parts of the companion paper on spectral uniformity.

- [Quadratic APN permutations](KeyAlternating/Quadratic.lean) satisfy (★).
  [Inverse cubing](KeyAlternating/InverseCube.lean) satisfies (★) without being crooked
  in every odd dimension at least five. [Exact power laws](KeyAlternating/StarPowers.lean)
  give the decay rate at every nonzero start.
- The [subfield test](KeyAlternating/PowerRate.lean) applies to permutations commuting with
  the half-width Frobenius. The [trace bound](KeyAlternating/TraceBounds.lean) yields a
  [worst-start comparison](KeyAlternating/EvenWindow.lean) against every one-step minimizer
  from step 25 through `2^m / 4` at sufficiently large even widths `2m`.
- [Editing inversion](KeyAlternating/NearInvolution.lean) gives a near-minimizing involution
  at each width `n ≥ 10`. [`Fast.all_widths`](KeyAlternating/AllWidths.lean) pairs it with
  the repeated multiplier. At sufficiently large widths the involution wins at step one.
  From step 109 the repeated multiplier wins by a factor of at least `N · 2^k` in both
  statistical distance and powered norm.
- For the separate sparse-edit construction,
  [`Even.reversal_of_estimates`](KeyAlternating/Comparators.lean) proves the comparison
  by step `4n²` from a large difference count and an upper bound on every powered norm.
  The existence of a permutation with both estimates and the prescribed one-step norm
  remains open in Lean.

### The homogeneous two-word family

[The two-word rule](KeyAlternating/Homogeneous.lean) is a permutation. It commutes with
scaling up to a power, has one-step norm one, and has a large error after one step.
For odd word sizes of at least three bits, the
[inverse-square choice](KeyAlternating/InverseSquare.lean) works.
For all sufficiently large word sizes [`Homogeneous.word_family`](KeyAlternating/WordParameters.lean)
chooses an exponent and a nonzero constant giving a unique root. The proof that the degree
grows more slowly than any positive power of the field size uses a
[prime divisor of the word size](KeyAlternating/WordIndex.lean). The proof of the
[singleton fiber](KeyAlternating/SingletonFiber.lean) sums the slopes from one point.

The [direction chain](KeyAlternating/DirectionChain.lean) gives the exact expectation of
every centered test of direction after any number of steps.
[Testing one direction](KeyAlternating/DirectionTest.lean)
gives a lower bound on statistical distance. Lean verifies the
[first four return terms](KeyAlternating/DirectionReturns.lean), the
[collision count](KeyAlternating/FiberEnergy.lean),
and the [curve-count identity and moment bounds](KeyAlternating/ReturnMoments.lean).
The [coefficient choice](KeyAlternating/ChooseCoefficient.lean) still assumes upper
bounds on the two- and three-return sums. The character-sum estimates, the long-run
decay profile, and the crossover asymptotics remain to be formalized.

## Results in Lean

The library proves these statements. Results 1 to 4 and 8 hold for each finite abelian group,
and the others for vector spaces over `𝔽₂`. The terms are in [docs/glossary.md](docs/glossary.md),
and the proofs are in [docs/notes.md](docs/notes.md).

1. After `r + 1` rounds, the error equals the distance of the difference chain after `r` steps
   from the uniform difference distribution.
2. The uniform difference distribution is stationary for the difference chain.
3. For `N ≥ 3`, no public permutation and no number of rounds gives the error 0.
4. Condition (★) on `P` says that the Gram matrix of the kernel is `(I + J)/N`. Under (★), the
   error after `r + 1` rounds is at most `½·√((N - 2)/Nʳ)`. For `𝔽₂ⁿ`, 3 rounds give an error
   less than `2^{-n/2-1}`.
5. Each crooked permutation satisfies (★). Each Gold map `x^{2^k+1}` on a field with `2ⁿ`
   elements, `n` odd and `gcd(k, n) = 1`, is crooked. So result 4 holds for each such cipher.
6. Take a permutation of `𝔽₂ⁿ` with `N ≥ 3`. One step of its difference chain multiplies the
   squared two-norm of some vector with sum 0 by `1/N` or more. The factor is at most `1/N` for
   all such vectors exactly under (★).
7. Examples, checked with `native_decide`:
   - The cube map on `𝔽₃₂` satisfies (★), and the inverse map on `𝔽₃₂` does not.
   - The map `x¹¹` on `𝔽₁₂₈` satisfies (★) but is not crooked.
8. For `N ≥ 3`, the error after `r + 1` rounds is at least `1/(2Nʳ)` for each public permutation.
9. A permutation without (★) has a one-step factor of at least `(N + 4√2)/N²`, for `4 ∣ N`.
   The proof uses the deviation `Δ` of the Gram matrix from (★), with `N²σ² = N + λ(Δ)`. Under
   (★), the excess of the difference chain after `r` steps is exactly `(N - 2)/Nʳ`.
10. The one-step factor does not rank the permutations by their error. The map `x⁵⁷` on `𝔽₁₂₈`
    does not satisfy (★). After 5 rounds its excess is smaller than the excess of every
    permutation with (★). After 3 and after 5 rounds its error is smaller than the error of the
    cube map. These checks use `native_decide`.
11. In even dimension `n ≥ 2`, no permutation satisfies (★), so each has a one-step factor of at
    least `(N + 4√2)/N²`. The inverse map has the one-step factor `((2^{n/2} + 2)/N)²`, and no
    power map has a smaller one.
12. Condition (★ₑ) is an even-dimension analogue of (★): the difference table is `J + H + 2R`,
    with a permutation matrix `R` and `H·Hᵀ = N·I - J`. It gives a one-step factor of at most
    `((√N + 2)/N)²`, with equality exactly when a vector with sum 0 is aligned. The inverse map
    satisfies it. Whether it gives the minimum over all permutations is open.
13. In each dimension, each anti-diagonal sum of the deviation `Δ` is `-N(N - 2)` modulo 3. The
    proof rotates the three pairings of a block of 4 inputs. So in even dimension `Δ` is nonzero
    on each anti-diagonal `a + a' = c`. At each character, `Δ` is `-1` modulo 3.
14. For each permutation, `‖Δ‖_F² ≤ (N - 2)·Λ·μ + (Λ - μ)·tr Δ`, where `Λ` bounds the slow
    directions and `μ` the fast directions of one step.
15. For each permutation, `tr(Δ³) ≤ Λ·‖Δ‖_F²`. So a positive signed count of triangles of `Δ`
    forces a slow direction.
16. More generally, `tr(G^{k+2}) ≤ N²c·tr(G^{k+1})` for each `k`, where `G` is the Gram matrix on
    vectors with sum 0. This ratio tends to `N²σ²` as `k` grows.
17. Rectangle test: for sets `A, B` of nonzero differences, the kernel mass on `A × B` is within
    `σ` times the norms of the centered indicators of its mean. Theorem 13's lower bound is the
    case of a subgroup. The rows of the Walsh table satisfy the group law
    `Σ_s W(u,s)W(u',w+s) = |Dual|·W(u+u',w)`. Rectangle sums count pairs, and in the Walsh basis
    they are block energies of the correlation matrix.
18. The ladder for (★ₑ): `N²σ² = N + 4 + 4λ`, where `λ` is the top eigenvalue of the twist
    matrix `T = (H·Rᵀ + R·Hᵀ)/2` on vectors with sum 0. A family of trace inequalities in the
    powers of `T` bounds `λ` from below. The first rung gives `N²σ² ≥ N + 2√N + 4 - 2K` when the
    twist number `τ = tr (H·Rᵀ)²` is at least `-K·N√N`.

The main open question is the minimum one-step factor in even dimension. The conjectured
value is `((√N + 2)/N)²`, the value of the inverse map. The notes reduce it to one statement
about the blocks through a base point (Conjecture 21). They also show that the tight case is a
question about symmetric designs (Proposition 22). These parts are on paper only.

The library has no `sorry`. The main theorems use only the standard axioms. The examples of
results 7 and 10 also trust the Lean compiler.

## Prior work

The main result is known for the cube map.

- Beyne, Leander and Schütt [BLS26] study the cipher with the cube map on `𝔽_{2^m}`, `m` odd.
  After `r + 1` rounds, it is pairwise independent with error `2^{-rm/2}` (Theorem 1). Their cipher
  also adds a key at the output, so their `r + 1` rounds match our `r + 2` rounds. Their key
  input is that the difference table of the cube map has the singular value `2^{-m/2}` on the
  nonzero differences (Lemma 14). This is condition (★). Our bound has the same rate. Its constant
  is smaller by a factor of about 2, because the proof stays in the two-norm.
- [BLS26, Lemma 4] states result 1 with operator norms. They credit an equal result to [LTV21,
  Lemma 2.7].
- [BLS26, Theorem 2] and [LTV21, Appendix A] bound the error for the inverse map.
- [LTV21, Lemma 3.3] gives the structure of the output differences of the cube map. Up to fixed
  bijections, each set of output differences is the complement of a hyperplane.
- The difference chain under independent round keys is the Markov cipher model of Lai, Massey and
  Murphy [LMM91].
- For a power map, condition (★) says that the derivative image is a cyclic difference set with
  Singer parameters. Dillon and Dobbertin [DD04] give the Kasami family at `n = 3k ± 1`.
- The teammate repository [XPM] states results 6, 8, 9, 11 and the comparison of result 10, with
  paper proofs and computations at larger sizes. This library checks them in Lean, result 10 at
  small size.

## What is new

- A lower bound for each permutation of `𝔽₂ⁿ`: the spectral uniformity of [BLS26] is at least
  `1/√N`. Equality holds exactly under condition (★) (notes, Theorem 4, result 6). For odd `n`,
  this answers the question of [BLS26, Section 7] for a function with a smaller spectral
  uniformity than the inverse map.
- A short proof that each crooked permutation satisfies (★) (notes, Theorem 5, result 5).
- Computations over all APN power permutations for `n ≤ 11`. They show maps that satisfy (★) but
  are not crooked: the Kasami maps of [DD04] (notes, Observation 6 and Conjecture 7). Lean checks
  the case `x¹¹` on `𝔽₁₂₈`.
- The one-step factor of [BLS26] is not the right measure of the error. A permutation without (★)
  can have a smaller error than all permutations with (★) (notes, Part II, result 10).
- The proofs in Lean, including [BLS26, Theorem 1] for all Gold maps. We know of no earlier
  formal proof of these bounds.

## Layout

| Path | Content |
|---|---|
| `KeyAlternating/Basic.lean` | the definitions |
| `KeyAlternating/DiffChain.lean` | the difference chain and its stationary distribution |
| `KeyAlternating/Mixing.lean` | results 1 and 4 |
| `KeyAlternating/RandomPerm.lean` | the comparison with a uniform random permutation |
| `KeyAlternating/Impossibility.lean` | result 3 |
| `KeyAlternating/Rounding.lean` | result 8 |
| `KeyAlternating/Crooked.lean` | crooked permutations satisfy (★) |
| `KeyAlternating/Gold.lean` | the Gold maps are crooked, and the bound for their ciphers |
| `KeyAlternating/Optimal.lean` | result 6 |
| `KeyAlternating/Gap.lean` | result 9 |
| `KeyAlternating/Blocks.lean` | the blocks, the rotation of pairings, and result 13 |
| `KeyAlternating/EvenDim.lean` | result 11, the bound for each permutation, and result 13 |
| `KeyAlternating/StarEven.lean` | result 12 |
| `KeyAlternating/Spread.lean` | results 14 to 16 |
| `KeyAlternating/Ladder.lean` | result 18 |
| `KeyAlternating/Subspace.lean`, `InversePair.lean`, `InverseUpper.lean` | result 11, the inverse map |
| `KeyAlternating/FastCheck.lean` | a fast decision procedure for (★) on bit vectors |
| `KeyAlternating/Examples.lean`, `ExamplesFast.lean` | the cube map on `𝔽₈`, and result 7 |
| `KeyAlternating/Reversal.lean` | result 10 |
| `docs/notes.md` | the proofs, the new results and the open questions |
| `docs/glossary.md` | the terms of the comments and the notes |
| `references/` | the papers |

Build with `lake exe cache get` and then `lake build`.

## References

- [BLS26] T. Beyne, G. Leander, I. Schütt. *Pairwise independence of AES-like block ciphers.*
  EUROCRYPT 2026. [ePrint 2025/1495](https://eprint.iacr.org/2025/1495).
- [LTV21] T. Liu, S. Tessaro, V. Vaikuntanathan. *The t-wise independence of
  substitution-permutation networks.* CRYPTO 2021. [ePrint 2021/507](https://eprint.iacr.org/2021/507).
- [LMM91] X. Lai, J. L. Massey, S. Murphy. *Markov ciphers and differential cryptanalysis.*
  EUROCRYPT 1991.
- [DD04] J. F. Dillon, H. Dobbertin. *New cyclic difference sets with Singer parameters.* Finite
  Fields and Their Applications, 2004.
- [XPM] The teammate repository `xor-permutation-mixing`, commit `4237b5d`.
