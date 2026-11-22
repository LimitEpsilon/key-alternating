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

## Results in Lean

The library proves these statements. Results 1 to 4 hold for each finite abelian group, and
results 5 to 7 for vector spaces over `𝔽₂`. The terms are in [docs/glossary.md](docs/glossary.md),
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

The library has no `sorry`. The main theorems use only the standard axioms. The examples of
result 7 also trust the Lean compiler. A full build takes about 1 minute after
`lake exe cache get`.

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

## What is new

- A lower bound for each permutation of `𝔽₂ⁿ`: the spectral uniformity of [BLS26] is at least
  `1/√N`. Equality holds exactly under condition (★) (notes, Theorem 4, result 6). For odd `n`,
  this answers the question of [BLS26, Section 7] for a function with a smaller spectral
  uniformity than the inverse map.
- A short proof that each crooked permutation satisfies (★) (notes, Theorem 5, result 5).
- Computations over all APN power permutations for `n ≤ 11`. They show maps that satisfy (★) but
  are not crooked: Kasami maps with `3k ≡ ±1 (mod n)` (notes, Observation 6 and Conjecture 7).
  Lean checks the case `x¹¹` on `𝔽₁₂₈`.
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
| `KeyAlternating/Crooked.lean` | crooked permutations satisfy (★) |
| `KeyAlternating/Gold.lean` | the Gold maps are crooked, and the bound for their ciphers |
| `KeyAlternating/Optimal.lean` | result 6 |
| `KeyAlternating/FastCheck.lean` | a fast decision procedure for (★) on bit vectors |
| `KeyAlternating/Examples.lean`, `ExamplesFast.lean` | the cube map on `𝔽₈`, and result 7 |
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
