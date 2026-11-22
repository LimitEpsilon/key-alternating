# Notes: pairwise independence from the difference chain

These notes give the proofs behind the Lean files, and the observations that the Lean files do
not contain yet. The proofs use the structured style of L. Lamport, *How to Write a Proof*. The
terms are the terms of [glossary.md](glossary.md).

Notation. `G` is the group, `N = |G|`, and `P` is the public permutation. `D(a,b) = ddt P a b`
is the difference table. `M(a,b) = D(a,b)/N` is the kernel. `G* = G ∖ {0}`. `J` is the matrix
with each entry 1, and `[·]` is 1 for a true statement and 0 otherwise.

Status of each statement:

| Statement | Lean | Prior work |
|---|---|---|
| Theorem 1 (pairs to differences) | `tv_pair_eq` | [BLS26, Lemma 4], [LTV21, Lemma 2.7] |
| Theorem 2 (collision step) | `coll_step`, `excess_coll_le` | new form of the argument |
| Theorem 3 (bound under (★)) | `tv_pair_le`, `Gold.pairwise_galoisField` | [BLS26, Theorem 1] for `x³`, same rate |
| Theorem 4 (lower bound on the spectral uniformity) | `one_div_le_of_contracts`, `contracts_iff_star` | not found in [BLS26] |
| Theorem 5 (crooked implies (★)) | `Crooked.star`, `Gold.crooked` | [BLS26, Lemma 14] for `x³` |
| Observation 6 (non-crooked optimal maps) | `ExamplesFast.star_not_crooked` for `x¹¹` on 𝔽₁₂₈ | not found |

The Lean form of Theorem 4 uses the contraction of one step on vectors with sum 0, not singular
values. `Contracts P c` says that one step multiplies each squared two-norm by `c` or less. The
smallest such `c` is `σ(P)²`. The proof in Lean uses two kinds of test vectors:
- `δₐ - U*` shows `1/N ≤ c` for each permutation.
- `δₐ - δₐ'`, with the row sums of the Gram matrix, shows that `c = 1/N` forces condition (★).

## Theorem 1. Pairs to differences

**Theorem 1.** For each `P`, each `r ≥ 0` and each `x ≠ x'`, the error after `r + 1` rounds
equals `Δ(δₐ Mʳ, U*)`. Here `a = x' - x`, `Δ` is the statistical distance and `U*` is the uniform
difference distribution.

⟨1⟩1. The output difference after `r` rounds has the law `δₐ Mʳ`.
  PROOF: By induction on `r`. The round key of round `r + 1` is uniform and independent of the
  earlier round keys. So `u = k + F⁽ʳ⁾(x)` is uniform and independent of the difference `d`. Then
  the next difference `P(u + d) - P(u)` has the law `M(d, ·)`.

⟨1⟩2. After round `r + 1`, the output pair is `(P u, P(u + d))`. Here `u` is uniform and
independent of `d`, and `d` has the law `δₐ Mʳ`.
  PROOF: By the proof of ⟨1⟩1.

⟨1⟩3. The map `(u, d) ↦ (P u, P(u + d))` is a bijection from `G × G*` to the pairs of distinct
elements. It takes the law of `(uniform u, d ~ U*)` to the uniform pair distribution.
  PROOF: The inverse map is `(y, y') ↦ (P⁻¹ y, P⁻¹ y' - P⁻¹ y)`.

⟨1⟩4. Q.E.D.
  PROOF: A bijection keeps the statistical distance. By ⟨1⟩2 and ⟨1⟩3 the two laws differ only in
  the law of `d`, and `u` is uniform in both.

## Theorem 2. The collision probability after one step

**Theorem 2.** Assume that `Σ_c M(a,c) M(a',c) ≤ A + B·[a = a']` for all `a, a' ∈ G*`. Then each
distribution `μ` on `G*` satisfies `coll(μM) ≤ A + B·coll(μ)`.

⟨1⟩1. `coll(μM) = Σ_{a,a'} μ(a) μ(a') Σ_c M(a,c) M(a',c)`.
  PROOF: Expand the square in `Σ_c (Σ_a μ(a) M(a,c))²`.

⟨1⟩2. Q.E.D.
  PROOF: Each `μ(a) μ(a')` is nonnegative, so the assumption bounds each term of ⟨1⟩1. The sum of
  `μ(a) μ(a') A` is `A`, and the sum of `μ(a) μ(a') B [a = a']` is `B coll(μ)`.

**Corollary.** Under condition (★), `A = B = 1/N`. Let `e(μ) = (N-1) coll(μ) - 1` be the excess.
Then `e(μM) ≤ e(μ)/N`, and `e(δₐ Mʳ) ≤ (N-2)/Nʳ`.
  PROOF: `e(μM) ≤ (N-1)(1 + coll μ)/N - 1 = e(μ)/N`. The start is `e(δₐ) = N - 2`.

## Theorem 3. The bound under condition (★)

**Theorem 3.** Assume condition (★). For each `r ≥ 0` and each `x ≠ x'`, the error after
`r + 1` rounds is at most `½ √((N-2)/Nʳ)`.

⟨1⟩1. For each distribution `μ` on `G*`, `(2 Δ(μ, U*))² ≤ e(μ)`.
  PROOF: The Cauchy–Schwarz inequality on the `N - 1` points of `G*` gives
  `(Σ_b |μ(b) - U*(b)|)² ≤ (N-1) Σ_b (μ(b) - U*(b))²`. The last sum is `coll(μ) - 1/(N-1)`.

⟨1⟩2. Q.E.D.
  PROOF: By Theorem 1, the error is `Δ(δₐ Mʳ, U*)`. By ⟨1⟩1 and the corollary of Theorem 2, its
  square is at most `(N-2)/(4Nʳ)`.

## Theorem 4. A lower bound on the spectral uniformity

In this section, `G = 𝔽₂ⁿ` with `n ≥ 2`. Let `K` be the kernel on `G*`, an `(N-1) × (N-1)`
matrix. Let `σ(P)` be the largest singular value of `K` on the vectors orthogonal to the
constant vector `1`. This `σ(P)` is the spectral uniformity of [BLS26] (there scaled by `N`).

**Theorem 4.** For each permutation `P` of `𝔽₂ⁿ`, `σ(P) ≥ 1/√N`. Equality holds exactly when
`P` satisfies condition (★).

⟨1⟩1. `K` has row sums 1 and column sums 1.
  PROOF: For `a ≠ 0`, `D(a,0) = 0` because `P` is injective. So row `a` of `K` has sum 1. For
  each `u`, exactly one `a` gives `P(u+a) - P(u) = b`. So column `b` of `D` has sum `N`, and
  `D(0,b) = 0` for `b ≠ 0`.

⟨1⟩2. The vector `1` is a left and a right singular vector of `K` with the singular value 1. The
space `1^⊥` is invariant under `K` and `Kᵀ`.
  PROOF: By ⟨1⟩1, `K1 = 1` and `Kᵀ1 = 1`.

⟨1⟩3. `‖K‖_F² ≥ 2(N-1)/N`. Equality holds exactly when `P` is APN.
  PROOF: For `a ≠ 0`, the solutions `u` of `P(u+a) + P(u) = b` come in pairs `{u, u+a}`. So each
  entry `D(a,b)` is even. Row `a` of `D` has entries `x_b ∈ {0, 2, 4, …}` with sum `N`. Then
  `Σ_b x_b² ≥ 2 Σ_b x_b = 2N`, with equality exactly when each `x_b ∈ {0, 2}`.

⟨1⟩4. Let `s₁ ≥ … ≥ s_{N-2}` be the singular values of `K` on `1^⊥`. Then
`Σ_i s_i² ≥ (N-2)/N`.
  PROOF: By ⟨1⟩2, `‖K‖_F² = 1 + Σ_i s_i²`. Use ⟨1⟩3.

⟨1⟩5. `σ(P)² = s₁² ≥ 1/N`.
  PROOF: The largest of `N - 2` numbers is at least their mean. Use ⟨1⟩4.

⟨1⟩6. Equality in ⟨1⟩5 holds exactly when `K Kᵀ = (I + J)/N`.
  ⟨2⟩1. ASSUME: `s₁² = 1/N`. PROVE: `K Kᵀ = (I + J)/N`.
    PROOF: By ⟨1⟩4, each `s_i² = 1/N`. So `K Kᵀ` is `1/N` on `1^⊥` and 1 on `1`. That matrix is
    `I/N + J/N`.
  ⟨2⟩2. ASSUME: `K Kᵀ = (I + J)/N`. PROVE: `s₁² = 1/N`.
    PROOF: On `1^⊥`, `J` is 0, so `K Kᵀ` is `I/N` there.
  ⟨2⟩3. Q.E.D.
    PROOF: By ⟨2⟩1 and ⟨2⟩2.

⟨1⟩7. Q.E.D.
  PROOF: By ⟨1⟩5 and ⟨1⟩6. Condition (★) says `K Kᵀ ≤ (I + J)/N` entrywise. The row sums of
  `K Kᵀ` are 1, and the row sums of `(I + J)/N` are also 1, so the inequality is an equality.

**Consequences.**
- No permutation of `𝔽₂ⁿ` contracts the two-norm distance of the difference chain faster than
  `1/√N` in one step. Theorem 3 reaches this rate.
- For odd `n`, the cube map has `σ = 1/√N` [BLS26, Lemma 14], which is the minimum. The inverse
  map has `σ > 1/√N` (numerically `1.34/√N` for `n = 5` and `1.09/√N` for `n = 9`). [BLS26,
  Section 7] asks for a function with a smaller spectral uniformity than the inverse map, or for a
  proof that none exists. For odd `n`, Theorem 4 and [BLS26, Lemma 14] answer this question.
- Equality needs an APN permutation. For even `n`, an APN permutation is known only for `n = 6`.
  So for each other even `n` that is known today, no known permutation reaches `1/√N`. The
  minimum for even `n` is open. [BLS26] conjecture `(2^{n/2} + 2)/N` for the inverse map.

## Theorem 5. Crooked permutations satisfy condition (★)

In this section, `G = 𝔽₂ⁿ`. `P` is crooked when, for each `a ≠ 0`, the set
`S_a = {P(u+a) + P(u)}` is the complement of a linear hyperplane `ker φ_a`, with `φ_a` a nonzero
linear form. The Gold maps `x^{2^k+1}` with `gcd(k, n) = 1` and odd `n` are crooked.

**Theorem 5.** Each crooked permutation satisfies condition (★).

⟨1⟩1. For `a ≠ 0`, `D(a,b) = 2·[φ_a(b) = 1]`.
  PROOF: `S_a` has `N/2` elements, and each element has an even number of solutions `u`, with
  sum `N`. So each element of `S_a` has exactly 2 solutions.

⟨1⟩2. For `a, a' ≠ 0`, `Σ_c D(a,c) D(a',c)` is `2N` when `φ_a = φ_{a'}` and `N` otherwise.
  PROOF: By ⟨1⟩1, the sum is `4·#{c : φ_a(c) = 1 and φ_{a'}(c) = 1}`. When the forms are equal,
  the set has `N/2` elements. Two different nonzero forms over `𝔽₂` are linearly independent. So
  the map `c ↦ (φ_a(c), φ_{a'}(c))` is onto `𝔽₂²`, and the set has `N/4` elements.

⟨1⟩3. The map `a ↦ φ_a` is injective on `G*`.
  ⟨2⟩1. For each `b ≠ 0`, `#{a ≠ 0 : φ_a(b) = 1} = N/2`.
    PROOF: Column `b` of `D` has sum `N` (Theorem 4, ⟨1⟩1). Use ⟨1⟩1.
  ⟨2⟩2. LET: `m(φ) = #{a ≠ 0 : φ_a = φ}` for each linear form `φ`, and
  `m̂(b) = Σ_φ m(φ) (-1)^{φ(b)}`. Then `m̂(b) = -1` for `b ≠ 0`, and `m̂(0) = N - 1`.
    PROOF: For `b ≠ 0`, `m̂(b) = (N-1) - 2·(N/2)` by ⟨2⟩1.
  ⟨2⟩3. The function `m₁ = [φ ≠ 0]` has the same transform as `m`.
    PROOF: For `b ≠ 0`, the forms with `φ(b) = 1` are half of all `N` forms.
  ⟨2⟩4. Q.E.D.
    PROOF: The transform is injective (Fourier inversion on `𝔽₂ⁿ`). So `m = m₁`, and each nonzero
    form is `φ_a` for exactly one `a`.

⟨1⟩4. Q.E.D.
  PROOF: By ⟨1⟩2 and ⟨1⟩3, the sum is `2N` when `a = a'` and `N` otherwise.

Note: ⟨1⟩3 is known for crooked maps (the hyperplanes are distinct). The proof by the column sums
is short, and it suits a formal proof.

## Observation 6. Optimal maps that are not crooked

We computed `σ(P)·√N` for each APN power permutation `x^e` of `𝔽₂ⁿ`, for `n = 5, 7, 9, 11`, up
to the cyclotomic classes of `e` and their inverses. The values are exact up to rounding.

| `n` | Classes with `σ = 1/√N` | Other APN classes (`σ√N`) |
|---|---|---|
| 5 | Gold `3`, `5` | `15` (inverse, 1.34) |
| 7 | Gold `3`, `5`, `9`, and `11` | `63` (1.17), `23` (1.52) |
| 9 | Gold `3`, `5`, `17` | `255` (1.09), `13` (1.90), `47` (1.93), `19` (2.31) |
| 11 | Gold `3`, `5`, `9`, `17`, `33`, and `43` | six classes, from 1.04 to 2.35 |

The classes `11` for `n = 7` and `43` for `n = 11` are not Gold classes, and they are not the
inverses of Gold classes. They are the Kasami exponents `2^{2k} - 2^k + 1` (or their inverses)
with `3k ≡ ±1 (mod n)`: `k = 2, 5` for `n = 7` and `k = 4, 7` for `n = 11`. For `n = 9`, no `k`
satisfies `3k ≡ ±1 (mod 9)`, and only the Gold classes are optimal.

Reason for the pattern. The Kasami exponent is `(2^{3k} + 1)/(2^k + 1)`. When `3k ≡ ±1 (mod n)`,
`2^{3k} + 1` is in the cyclotomic class of `3`. So the Kasami map is the cube map composed with
the inverse of the Gold map `x^{2^k + 1}`, up to a Frobenius map.

These maps are not crooked. For `x¹¹` on 𝔽₁₂₈, Lean checks this with a witness
(`not_crooked_pow11`): two elements outside the output differences of some `a` have a sum inside
them. So condition (★) is weaker than crookedness. For the general case, the crooked power maps
are the Gold maps (Kyureghyan, 2007, to be checked).

**Conjecture 7.** Let `x^e` be an APN power permutation of `𝔽₂ⁿ`. Then `σ = 1/√N` exactly when
`e` or its inverse is in one of these classes:
- a Gold class `2^k + 1`,
- a Kasami class `2^{2k} - 2^k + 1` with `3k ≡ ±1 (mod n)`.

## References

- [BLS26] T. Beyne, G. Leander, I. Schütt. *Pairwise independence of AES-like block ciphers.*
  EUROCRYPT 2026. ePrint 2025/1495.
- [LTV21] T. Liu, S. Tessaro, V. Vaikuntanathan. *The t-wise independence of
  substitution-permutation networks.* CRYPTO 2021. ePrint 2021/507.
- [LMM91] X. Lai, J. L. Massey, S. Murphy. *Markov ciphers and differential cryptanalysis.*
  EUROCRYPT 1991.
- G. Kyureghyan. *Crooked maps in F_{2^n}.* Finite Fields and Their Applications, 2007.
- L. Lamport. *How to write a proof.* American Mathematical Monthly, 1995.
