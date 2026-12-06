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
| Observation 6 (non-crooked optimal maps) | `ExamplesFast.star_not_crooked` for `x¹¹` on 𝔽₁₂₈ | Kasami family: Dillon–Dobbertin, see [XPM, APN pair designs] |
| Theorem 8 (rounding lower bound) | `tv_pair_ge` | [XPM, direct TV lower bounds], general form |
| Theorem 9 (the optimum of (★) is isolated) | `contracts_iff_delta`, `delta_test`, `gap` | [XPM, APN pair designs] has `N + 4`, the bound `N + 4√2` is new |
| Theorem 10 (exact excess under (★)) | `excess_eq_of_star` | [XPM, APN pair designs] |
| Observation 11 (a reversal at 7 bits) | `Reversal.pow57_excess_lt_star`, `Reversal.pow57_tv_lt_cube` | numbers of [XPM, seven-bit census] |
| Theorem 12 (no (★) in even dimension) | `not_star_of_even`, `even_gap` | [XPM, APN pair designs], via Carlet |
| Theorem 13 (the inverse map is optimal among power maps) | `Even.inv_optimal` | [XPM, inverse pair spectrum] |
| Theorem 14 (condition (★ₑ)) | `StarEven.contracts`, `StarEven.optimal_iff`, `StarEven.le_of_contracts`, `Even.inv_starEven` | new |
| Theorem 15 (anti-sparsity of `Δ` in even dimension) | `qchar_mod_three`, `three_dvd_antidiag_add`, `antidiag_not_dvd`, `exists_delta_antidiag` | new |
| Theorem 16 (slow, fast and spread) | `spread_le`, `spread_le_of_apn` | new |
| Theorem 17 (the third moment) | `cube_le` | new |
| Theorem 18 (the power family) | `moment_le`, `pow_trace_le`, `trace_deltaM_mul_gramM_pow` | standard moment method, in this setting new |
| Theorem 19 (the group law and the rectangle test) | `walsh_conv`, `rect_le`, `subspace_bound`, `sum_ddt_rect`, `sum_ddt_walsh` | new |
| Theorem 20 (the ladder) | `contracts_iff_twist`, `ladder`, `rung`, `rung_of_twist` | new |
| Canonical defect, Conjecture 21, Proposition 22 | paper only | new |

The Lean form of Theorem 4 uses the one-step factor on vectors with sum 0, not singular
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

The "if" direction is known. For a power map, condition (★) says that the derivative image
`{(x+1)^e + x^e}` is a cyclic difference set with Singer parameters. Dillon and Dobbertin prove
this for the Kasami powers at `n = 3k ± 1` with `k` even. [XPM, APN pair designs] gives this
reduction and the reference. The "only if" direction is open in general.

# Part II. The one-step factor and the actual error

Part I measures a permutation by its one-step factor `σ(P)²`, that is the smallest `c` with
`Contracts P c`. This part asks whether that measure ranks the permutations correctly. The
answer is no. A permutation without condition (★) can have a smaller error than every
permutation with condition (★). The results here follow the teammate repository [XPM]. Lean
checks them at small size.

Notation. `ρ(P)` is the limit of `d(r)^{1/r}`, where `d(r)` is the error after `r + 1` rounds
from the worst start. It is the spectral radius of `K - U*` on the vectors with sum 0, while
`σ(P)` is its largest singular value. So `ρ(P) ≤ σ(P)`. Equality holds when the kernel is normal,
for example when `P` is an involution.

## Theorem 8. A lower bound for each cipher

**Theorem 8.** Let `N ≥ 3`. For each `P`, each `r ≥ 0` and each inputs `x, x'`, the error after
`r + 1` rounds is at least `1/(2Nʳ)`. So `ρ(P) ≥ 1/N`.

⟨1⟩1. For each `b ≠ 0`, the probability `p_b` of the output difference `b` is `k_b/Nʳ` for a
natural number `k_b`.
  PROOF: By Theorem 1, ⟨1⟩1, the law is over the `Nʳ` lists of round keys.

⟨1⟩2. For each `b ≠ 0`, `|p_b - 1/(N-1)| ≥ 1/((N-1)Nʳ)`.
  PROOF: `|p_b - 1/(N-1)| = |k_b(N-1) - Nʳ| / ((N-1)Nʳ)`. The numerator is a nonzero integer.
  If it were 0, then `N - 1` would divide `Nʳ`. But `N - 1` and `N` have no common factor and
  `N - 1 ≥ 2`.

⟨1⟩3. Q.E.D.
  PROOF: Add ⟨1⟩2 over the `N - 1` nonzero `b`, and use Theorem 1. The error is half of the sum.

[XPM, direct TV lower bounds] gives a sharper form: with `D` paths and `M` cells, the error is at
least `b(M-b)/(MD)` for `b = D mod M`. For pairs, the paths come in pairs `{u, u + a}`, and then
`ρ(P) ≥ 2/N`.

## Theorem 9. The optimum of condition (★) is isolated

Let `G = D·Dᵀ` be the integer Gram matrix of the table on the nonzero differences. Let
`Δ = G - N(I + J)` be its deviation from condition (★). Condition (★) says `Δ ≤ 0` entry by
entry, and the row sums then force `Δ = 0`.

**Theorem 9.** Let `G = 𝔽₂ⁿ`, `4 ∣ N`, `N ≥ 4`.
1. For each `P`, one step contracts by `c` exactly when `⟨h, Δh⟩ ≤ (N²c - N)‖h‖²` for each `h`
   with sum 0. So `N²σ² = N + λ`, where `λ` is the largest eigenvalue of `Δ` on these vectors.
2. If `P` does not satisfy condition (★), then `σ(P)² ≥ (N + 4√2)/N²`.

⟨1⟩1. Statement 1.
  PROOF: `N²‖hM‖² = Σ h(a)h(a')G(a,a') = N‖h‖² + N(Σ h)² + ⟨h, Δh⟩`, and `Σ h = 0`.

⟨1⟩2. If one step contracts by `c` and `N ≥ 3`, then `⟨x, Δx⟩ ≤ (N²c - N)‖x‖²` for each `x`
with `x(0) = 0`, also when `Σ x ≠ 0`.
  PROOF: Each row of `G` has the sum `N²` over the nonzero differences, so each row of `Δ` has
  sum 0. Let `h` be the projection of `x` onto the vectors with sum 0. Then `⟨h, Δh⟩ = ⟨x, Δx⟩`
  and `‖h‖ ≤ ‖x‖`. Theorem 4 gives `N²c - N ≥ 0`.

⟨1⟩3. CASE: `P` is not APN.
  PROOF: Some row `a` has an entry of at least 4, so `Σ_b D(a,b)² ≥ 2N + 8`. Test with
  `δₐ - U*`. This gives `N²c ≥ N + 4 + 4N/(N-2) > N + 4√2`.

⟨1⟩4. CASE: `P` is APN. Assume `N²c - N < 4√2` and find a contradiction.
  ⟨2⟩1. `Δ = 4E`, with `E` an integer matrix that is symmetric and has 0 on the diagonal and row
  sums 0.
    PROOF: Each entry of `D` is even, and `4 ∣ N`. An APN row has `Σ_b D(a,b)² = 2N`.
  ⟨2⟩2. Each entry of `E` is -1, 0 or 1.
    PROOF: ⟨1⟩2 with `x = δ_p ± δ_q` gives `±8E(p,q) < 8√2 < 16`.
  ⟨2⟩3. Let `p, q, s` be distinct, with `E(p,q) ≠ 0` and `E(q,s) ≠ 0`. Then
  `E(p,s) = -E(p,q)E(q,s)`.
    PROOF: Use ⟨1⟩2 with `x = E(p,q)δ_p + √2·δ_q + E(q,s)δ_s`. Then `‖x‖² = 4` and
    `⟨x, Δx⟩ = 16√2 + 8E(p,q)E(q,s)E(p,s)`. So the product is negative, and ⟨2⟩2 gives the
    value.
  ⟨2⟩4. Some `E(v,b) = 1`.
    PROOF: Condition (★) fails, and the diagonal is 0. Use ⟨2⟩2.
  ⟨2⟩5. `E(b,c) = -E(v,c)` for each `c ∉ {0, v, b}`.
    PROOF: If `E(v,c) ≠ 0`, use ⟨2⟩3 with `(b, v, c)`. If `E(v,c) = 0` and `E(b,c) ≠ 0`, then
    ⟨2⟩3 with `(v, b, c)` gives `E(v,c) ≠ 0`, a contradiction.
  ⟨2⟩6. Q.E.D.
    PROOF: Let `R = Σ_{c ∉ {0,v,b}} E(v,c)`. The row `v` gives `0 + 1 + R = 0`. The row `b`
    gives `1 + 0 - R = 0` by ⟨2⟩5. So `R = -1` and `R = 1`.

⟨1⟩5. Q.E.D.
  PROOF: By ⟨1⟩3 and ⟨1⟩4.

So `N·σ ≥ √(N + 4√2)` without condition (★). The value `√(N + 4)` is never reached: it would
need `λ(E) ≤ 1`. Then `I - E` is the Gram matrix of unit vectors with the inner products 0 and
±1, and the row sums force `E = 0`. The steps ⟨2⟩2 to ⟨2⟩6 make this quantitative.

This argument uses only the integer structure of `Δ`, so it gives only constants. A random
search covered integer matrices `E` with these properties and up to 14 rows. The smallest
largest eigenvalue that it found was about 1.692 (support only, not proof). So this method cannot pass about
`N + 6.8`.

Theorem 12 combines Theorem 9 with the fact that condition (★) forces `n` odd.

## Theorem 10. The exact excess under condition (★)

**Theorem 10.** Under condition (★), the excess after `r` steps is exactly `(N-2)/Nʳ` from each
nonzero start.

⟨1⟩1. Under condition (★), `G = (I + J)/N` on `G*`.
  PROOF: Condition (★) gives `≤` entrywise. Both sides have row sums 1.

⟨1⟩2. Q.E.D.
  PROOF: With ⟨1⟩1, the proof of Theorem 2 gives an equality: `coll(μK) = (1 + coll μ)/N`. So
  the excess is divided by exactly `N` at each step, and it starts at `N - 2`.

## Observation 11. A reversal at 7 bits

Take `N = 128`, the field `𝔽₂[X]/(X⁷+X+1)`, and `P = x⁵⁷`, a Kasami power map. It is APN, but
it does not satisfy condition (★): the intersections `|D_1 ∩ cD_1|` take the values 28, 32 and
36 [XPM, seven-bit census]. Lean checks these statements.

1. `σ(x⁵⁷)² ≥ (N + 4√2)/N²`, so its one-step factor is worse than that of each permutation
   with condition (★) (Theorem 9).
2. After 4 steps, that is 5 rounds, its excess from each start is smaller than the excess of each
   permutation with condition (★) from each start (Theorem 10 and an exact count).
3. After 3 rounds and after 5 rounds, its error is smaller than the error of the cube map, for
   all inputs.

The exact values, from the worst start, are below. Here `e*` is the excess `(N-2)/Nʳ` of
condition (★), and the last column compares the errors with the cube map.

| Rounds | Steps `r` | Excess of `x⁵⁷` / `e*` | Error of `x⁵⁷` | Error of `x³` | Ratio |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1.000 | 0.496 | 0.496 | 1.000 |
| 3 | 2 | 1.000 | 3.29e-2 | 3.46e-2 | 0.950 |
| 4 | 3 | 1.000 | 3.18e-3 | 3.19e-3 | 0.998 |
| 5 | 4 | 0.614 | 2.20e-4 | 2.84e-4 | 0.775 |
| 7 | 6 | 0.325 | 1.33e-6 | 1.90e-6 | 0.698 |
| 11 | 10 | 0.086 | 3.54e-11 | 1.21e-10 | 0.292 |
| 15 | 14 | 0.035 | 1.51e-15 | 8.26e-15 | 0.182 |

The table matches the rates of [XPM, seven-bit census]: `√N·ρ(x⁵⁷) = 0.8727`, while
`√N·σ(x⁵⁷) > 1` and `√N·ρ = √N·σ = 1` for the cube map. The excess of `x⁵⁷` equals `e*` for the
first 3 steps. At step 1 the reason is that `x⁵⁷` is APN. We have no proof yet for steps 2 and 3.

**Interpretation.** The one-step factor `σ²` gives the bound of Theorem 3, which holds after
every number of rounds and with a prefactor that does not depend on `n`. But it does not rank
the permutations by their actual error. The actual rate is `ρ`, and `ρ` can be below `1/√N`
without condition (★). [XPM, Kasami reversals] proves `ρ < 1/√N < σ` for `x²⁴¹` at 127 bits.
For odd `n`, condition (★) gives `ρ = 1/√N`, and at some widths a permutation has a smaller `ρ`.
Theorem 8 gives `ρ ≥ 1/N` for each permutation. Which permutations minimize `ρ` is open.

## Theorem 12. No condition (★) in even dimension

**Theorem 12.** Let `G = 𝔽₂ⁿ` with `n ≥ 2` even. No permutation satisfies condition (★). So each
permutation has `σ(P)² ≥ (N + 4√2)/N²`, that is `N·σ(P) ≥ √(N + 4√2)`.

The Walsh transform is `W(u,w) = Σ_x χ(u(x) + w(P x))` for linear forms `u, w`. For a fixed
`u ≠ 0` put `d(b) = Σ_a χ(u(a)) D(a,b)`, where `χ(z) = (-1)^z`.

⟨1⟩1. `Σ_w W(u,w)² = |Dual|·N`.
  PROOF: `W(u,w)² = Σ_{x,a} χ(u(a)) χ(w(P(x+a) - P x))`. Sum over `w`. Character orthogonality
  keeps only `P(x+a) = P x`, that is `a = 0`, because `P` is injective.

⟨1⟩2. `Σ_w W(u,w)⁴ = |Dual|·Σ_b d(b)²`.
  PROOF: By the proof of ⟨1⟩1, `W(u,w)² = Σ_z d(z) χ(w(z))`. Square it and sum over `w`. Only
  the pairs `z = z'` remain.

⟨1⟩3. Under condition (★), `Σ_b d(b)² = 2N²`.
  ⟨2⟩1. Under condition (★), the integer Gram matrix `Σ_b D(a,b) D(c,b)` on all differences is
  `N·[a≠0][c≠0] + N·[a=c] + (N² - N)·[a=c=0]`.
    PROOF: On the nonzero differences this is Theorem 10, ⟨1⟩1. The row 0 of `D` is `N·δ₀`, and
    the column 0 is 0 at the nonzero rows.
  ⟨2⟩2. Q.E.D.
    PROOF: Expand `Σ_b d(b)²` with ⟨2⟩1. The three terms give `N·(Σ_{a≠0} χ(u(a)))² = N`,
    `N·Σ_a χ(u(a))² = N²`, and `N² - N`.

⟨1⟩4. Q.E.D.
  PROOF: Each integer `z` has `z⁴ ≡ z² (mod 3)`. By ⟨1⟩1, ⟨1⟩2 and ⟨1⟩3, 3 divides
  `|Dual|·N·(2N - 1)`. A vector space over `𝔽₂` has no element of order 3, so 3 divides neither
  `|Dual|` nor `N`. So `N ≡ 2 (mod 3)`, and `n` is odd. Theorem 9 gives the bound.

This proof uses only the rows of the Gram matrix. [XPM, APN pair designs] uses its columns and
cites Carlet for the fourth moment of the Walsh transform.

## Theorem 13. The inverse map is optimal among power maps

Let `K` be a field with `N = h²` elements, `h = 2^m`, `m ≥ 1`. Let `I` be the inverse map with
`I(0) = 0`, and let `ψ(v) = (-1)^{Tr v}`.

**Theorem 13.** The one-step factor of `I` is exactly `((h + 2)/N)²`. Each permutation that
commutes with `x ↦ x^h` has a one-step factor of at least this value. This includes each power
map.

⟨1⟩1. Let `S` be a subgroup with `h` elements. Assume that each nonzero `a ∈ S` has at least `2h`
inputs `x` with `P(x+a) - P(x) ∈ S`. Then the one-step factor is at least `((h + 2)/N)²`.
  PROOF: Test with `f = 1_{S∖0} - p` on the nonzero differences, `p = 1/(h+1)`, so `Σ f = 0`.
  The rows and the columns of `K` have sum 1 on the nonzero differences. So `⟨f, fK⟩ ≥ (h-1)(2/h - p)`
  and `‖f‖² = (h-1)(1-p)`. The Cauchy–Schwarz inequality gives
  `c ≥ (⟨f, fK⟩/‖f‖²)² ≥ ((h+2)/N)²`.

⟨1⟩2. Let `S = {x : x^h = x}`. Then `|S| = h`, and the map `T(x) = x + x^h` takes `K` onto `S`
with fibers of `h` elements.
  PROOF: `S` is the kernel of the additive map `T`, and `T` takes values in `S` because
  `x^{h²} = x`. The fibers of `T` are cosets of `S`, so `|image|·|S| = N = h²` with
  `|image| ≤ |S|`. The elements of `S` are roots of `X^h - X`, so `|S| ≤ h`. Hence `|S| = h` and
  the image is `S`.

⟨1⟩3. If `P` commutes with `x ↦ x^h`, then the assumption of ⟨1⟩1 holds for this `S`.
  PROOF: Take `a ∈ S`, `a ≠ 0`. For `x ∈ S`, both `P(x+a)` and `P x` are in `S`. For the `h`
  solutions of `T(x) = a`, `x + a = x^h`, so `P(x+a) - P(x) = T(P x) ∈ S`. The two sets are
  disjoint, because `T = 0` on `S`.

⟨1⟩4. For nonzero `a, b`, `D(a,b) = 2·[ab = 1] + 1 + ψ((ab)⁻¹)`.
  PROOF: The inputs `x = 0` and `x = a` give the output difference `a⁻¹`. For the other `x`, put
  `x = az`. The equation becomes `z² + z = (ab)⁻¹`. It has 2 solutions if `Tr((ab)⁻¹) = 0` and
  none otherwise, because the image of `z ↦ z² + z` is the kernel of the trace.

⟨1⟩5. The one-step factor of `I` is at most `((√N + 2)/N)²`.
  PROOF: By ⟨1⟩4, `D = J + C + 2R` on the nonzero differences, with `C(a,b) = ψ((ab)⁻¹)` and
  `R(a,b) = [b = a⁻¹]`. Additive orthogonality gives `C·Cᵀ = N·I - J`. The entry at `b = a⁻¹`
  is 4, because `Tr 1 = 0` in even dimension. So `I` satisfies condition (★ₑ) with `π(a) = a⁻¹`,
  and Theorem 14 gives the bound.

⟨1⟩6. Q.E.D.
  PROOF: ⟨1⟩1 to ⟨1⟩3 give the lower bound, and `I` commutes with `x ↦ x^h`. ⟨1⟩5 gives the
  upper bound for `I`, with `√N = h`. A power map `x^d` commutes with `x ↦ x^h`.

So `N·σ(I) = 2^{n/2} + 2` in even dimension, which is the value that [BLS26, Section 7]
conjectures. [XPM, inverse pair spectrum] gives these proofs. The unrestricted minimum over all
permutations in even dimension is open: Theorem 12 gives `N·σ ≥ √(N + 4√2)`, and the inverse map
gives `√N + 2`.

## Theorem 14. Condition (★ₑ)

This section looks for an analogue of condition (★) in even dimension. It starts from the
principle that gives condition (★).

**Where condition (★) comes from.** The `N - 2` nontrivial eigenvalues of `N²·M·Mᵀ` have the sum
`Σ D(a,b)² - N²`. This sum is at least `N(N - 2)`, so the largest eigenvalue is at least `N`
(Theorem 4). Equality needs an APN permutation and equal eigenvalues, and this is condition (★).
For an APN permutation, put `H = D - J` on the nonzero differences, a `±1` matrix with row
sums 1. Then `D·Dᵀ = (N + 1)·J + H·Hᵀ`. So condition (★) says `H·Hᵀ = N·I - J`: the part of the
table that differs from uniform has `N - 2` equal singular values. Theorem 12 shows that this is
impossible in even dimension. Lean does not check this reformulation.

**Definition.** Let `π` be a permutation of the differences with `π(0) = 0`. Let `R` be its
permutation matrix and `H = D - J - 2R` on the nonzero differences. Condition (★ₑ) says:
- `D(a, π a) = 4` for each nonzero `a`,
- `H·Hᵀ = N·I - J`.

Each entry of `H` is odd and each row of `H` has the squared norm `N - 1`. So `H` is a `±1`
matrix, and `D` has the entries 0, 2 and 4, with exactly one 4 in each row.

**Theorem 14.** Assume condition (★ₑ). Let `S = R·Hᵀ` and let `μ` be the largest value of
`⟨Sx, x⟩` for unit vectors `x` with sum 0. Then:
1. `N²σ² = N + 4 + 4μ`, and `N/(N - 2) ≤ μ ≤ √N`.
2. So `N + 4 + 4N/(N - 2) ≤ N²σ² ≤ (√N + 2)²`.
3. `N·σ = √N + 2` exactly when some nonzero `x` with sum 0 satisfies `Sx = √N·x`. Otherwise
   `N·σ < √N + 2`.

⟨1⟩1. Let `f` have sum 0 and `f(0) = 0`. Then `N·(fM)(b) = (fH)(b) + 2f(π⁻¹ b)` for each `b`.
  PROOF: For `b ≠ 0`, `D(a,b) = H(a,b) + 1 + 2·[b = π a]`, and `Σ f = 0` removes the term 1.
  For `b = 0`, both sides are 0, because `π⁻¹(0) = 0`.

⟨1⟩2. `‖fH‖² = N‖f‖²`.
  PROOF: Expand the square. The rows of `H` give `N‖f‖² - (Σ f)²`.

⟨1⟩3. `N²‖fM‖² = (N + 4)‖f‖² + 4⟨fH, f∘π⁻¹⟩`.
  PROOF: Expand `‖fH + 2·f∘π⁻¹‖²` with ⟨1⟩1 and ⟨1⟩2. The permutation `π` keeps `‖f‖`.

⟨1⟩4. The upper bound in 2.
  PROOF: The Cauchy–Schwarz inequality and ⟨1⟩2 give `⟨fH, f∘π⁻¹⟩ ≤ √N‖f‖²`.

⟨1⟩5. Statement 3.
  ⟨2⟩1. `‖fH - √N·(f∘π⁻¹)‖² = 2√N·(√N‖f‖² - ⟨fH, f∘π⁻¹⟩)`.
    PROOF: Expand the square with ⟨1⟩2.
  ⟨2⟩2. If an aligned `f` exists, then `N·σ = √N + 2`.
    PROOF: ⟨1⟩3 gives `N²‖fM‖² = (√N + 2)²‖f‖²` for this `f`.
  ⟨2⟩3. If no aligned `f` exists, then `N·σ < √N + 2`.
    PROOF: The unit sphere of the vectors with sum 0 is compact, so the cross term
    `⟨fH, f∘π⁻¹⟩` has a maximum `μ` on it. ⟨2⟩1 gives `μ < √N` at the maximizer. The cross
    term is homogeneous of degree 2, so it is at most `μ‖f‖²` for each `f`. Then ⟨1⟩3 shows
    that one step contracts by `(N + 4 + 4μ)/N² < ((√N + 2)/N)²`.
  ⟨2⟩4. Q.E.D.

⟨1⟩6. The lower bound in 2.
  PROOF: The trace of `S` is `N - 1`, because `H(a, π a) = 4 - 1 - 2 = 1`. Also
  `⟨S·1, 1⟩ = -(N - 1)`. So the trace of `S` on the vectors with sum 0 is `N`, and `μ ≥ N/(N - 2)`.
  In Lean, the test vector `δₐ - U*` and the row `a` give the same bound, as in the proof of
  Theorem 9. That proof uses only the entry 4, so the bound holds for each permutation that is
  not APN.

⟨1⟩7. Q.E.D.

The inverse map satisfies condition (★ₑ) (Theorem 13, ⟨1⟩5), and Theorem 13 shows that it has
equality in statement 3.

**Status.** Statement 3 is an iff inside condition (★ₑ). Among the permutations with
condition (★ₑ), alignment marks the largest one-step factor, and the inverse map has it. An iff
like `contracts_iff_star` for all permutations needs two more facts. Both are open:
- (A) Each permutation with condition (★ₑ) is aligned. Otherwise some permutation is better
  than the inverse map. Proposition 22 turns (A) into a question about designs, and (A) holds
  at `n = 4`.
- (B) Each permutation with `N·σ ≤ √N + 2` satisfies condition (★ₑ). With (A), this makes
  `√N + 2` the minimum in even dimension.

The proof of `contracts_iff_star` cannot give (B). At `1/N` the trace bound has no slack, so
each test vector is tight. At `((√N + 2)/N)²` the row test allows `Σ_b D(a,b)² ≈ 2N + 4√N`, so
a row can have about `√N/2` entries 4. Theorem 9 shows that the integer structure of the Gram
matrix gives only `N²σ² ≥ N + O(1)`. Condition (★ₑ) also gives only `N + O(1)` from below
(statement 2). The inverse map has `N²σ² = N + 4√N + 4`. So the open gap is of the order `√N`
in `N²σ²`, and two outcomes are possible:
- The minimum is near `√N + 2`. Then a lower bound of the order `√N` needs global structure,
  for example the Walsh transform or a subfield as in Theorem 13.
- Some permutation has `N²σ² = N + O(1)`. Its Gram matrix is then condition (★) plus a small
  correction, unlike the inverse map, and condition (★ₑ) is the wrong analogue.

An APN permutation has `Σ_b D(a,b)² = 2N` in each row, so the trace argument cannot separate it
from condition (★). Only Theorem 12 does. So an APN permutation in even dimension is the natural
test for the second question. The only known example is the permutation of Browning, Dillon,
McQuistan and Wolfe at `n = 6`.

Numerical checks (support only, not proof):
- Among the power maps at `n = 4, 6, 8`, only the class of the inverse map satisfies
  condition (★ₑ).
- At `n = 4`, a search by random swaps found no permutation with `N·σ < 6 = √N + 2`. Each
  permutation that it found with `N·σ < 6.4` satisfies condition (★ₑ).

## Theorem 15. Anti-sparsity of `Δ` in even dimension

Let `n ≥ 2` be even, so `N ≡ 1 (mod 3)`. For a linear form `u`, let `Q(u)` be the quadratic form of
`Δ` at the character `χ(u(·))` on the nonzero differences. For `c ≠ 0`, let `e(c)` be the sum of
`Δ(a, a')` over the nonzero pairs with `a + a' = c`.

**Theorem 15.** For each permutation:
1. `Q(u) ≡ -1 (mod 3)` for each `u ≠ 0`.
2. `e(c) ≡ -N(N - 2) (mod 3)` for each `c ≠ 0`, in each dimension. In even dimension `e(c)` is
   therefore not a multiple of 3. So each anti-diagonal has a nonzero entry of `Δ`.

⟨1⟩1. For `u ≠ 0`, `Σ_b d_u(b)² = 2N² + Q(u)`, with `d_u` as in Theorem 12.
  PROOF: The computation of Theorem 12, ⟨1⟩3, without condition (★). The deviation from the
  Gram matrix of condition (★) is `Δ` on the nonzero differences, and 0 elsewhere.

⟨1⟩2. Statement 1.
  PROOF: `Σ_w W(u,w)⁴ = |Dual|·(2N² + Q(u))` by ⟨1⟩1, and `Σ_w W(u,w)² = |Dual|·N`. Each
  integer has `z⁴ ≡ z² (mod 3)`, and 3 does not divide `|Dual|`. So
  `2N² + Q(u) ≡ N (mod 3)`, and `N ≡ 1` gives `Q(u) ≡ -1`.

⟨1⟩3. Let `S(c)` be the set of triples `(x, a, y)` with `a ∉ {0, c}` and
`P(x) + P(x + a) + P(y) + P(y + a + c) = 0`. Then `e(c) = |S(c)| - N(N - 2)`.
  PROOF: For `a ∉ {0, c}`, the Gram entry `Σ_b D(a,b)·D(a + c, b)` counts the pairs `(x, y)` in
  the definition of `S(c)`, and `Δ(a, a + c)` is this count minus `N`. There are `N - 2` such `a`.

⟨1⟩4. `|S(c)|` is a multiple of 3.
  PROOF: The four points `x, x + a, y, y + a + c` form a block, and `(x, a, y)` marks one of its
  three pairings. The map `(x, a, y) ↦ (x, x + y + a + c, x + a)` moves the partner of `x` to the
  next point. It maps `S(c)` to itself, its third power is the identity, and it has no fixed
  point because `a ≠ c`. So its orbits on `S(c)` have 3 elements each.

⟨1⟩5. Q.E.D.
  PROOF: Statement 2 follows from ⟨1⟩3 and ⟨1⟩4. In even dimension `N ≡ 1`, so
  `-N(N - 2) ≡ 1 (mod 3)`.

Lean checks statement 2 as `three_dvd_antidiag_add` (`Blocks.lean`) and `antidiag_not_dvd`. The
proof of statement 2 uses no Walsh transform. In odd dimension `N ≡ 2`, so `N(N - 2) ≡ 0` and
condition (★) is allowed. So the parity of `n` enters through the count of the 3 pairings of a
block.

## Theorem 16. Slow, fast and spread

Let `Λ` and `-μ` bound the quadratic form of `Δ` on the vectors `h` with sum 0:
`-μ‖h‖² ≤ ⟨h, Δh⟩ ≤ Λ‖h‖²`. By Theorem 9, `Λ = N²c - N` for a one-step factor `c`. The bound
`μ` says that one step keeps at least the factor `(N - μ)/N²` of each squared norm. A large `Λ`
is a slow direction, and a large `μ` is a fast direction.

**Theorem 16.** For each permutation and `N ≥ 3`,
`‖Δ‖_F² ≤ (N - 2)·Λ·μ + (Λ - μ)·tr Δ`. For an APN permutation, `tr Δ = 0`, so
`Λ·μ ≥ ‖Δ‖_F²/(N - 2)`.

⟨1⟩1. Let `Π` be the projection onto the vectors with sum 0 and the value 0 at 0. Then
`X = ΛΠ - Δ` and `Y = Δ + μΠ` are positive semidefinite.
  PROOF: The quadratic forms of `Π` and `Δ` at `x` are those at `Πx`, because the rows of `Δ`
  have sum 0. Apply the two bounds to `Πx`.

⟨1⟩2. `tr(XY) ≥ 0`.
  PROOF: Write `Y = S²` with `S` the square root of `Y`. Then `tr(XY) = tr(SXS) ≥ 0`.

⟨1⟩3. Q.E.D.
  PROOF: `ΠΔ = ΔΠ = Δ` on the nonzero differences, and `tr(Π²) = N - 2`. Expand `tr(XY)`.

So a spread deviation forces a slow direction or a fast direction.

## Density and fast directions

Theorem 16 reduces a lower bound of the order `√N` to two inputs:
- (i) density: `‖Δ‖_F² ≥ ρN²` for a constant `ρ > 0`,
- (ii) no strong fast direction: `μ ≤ C√N`.

Then `Λ ≥ ρ√N/C` for an APN permutation. Neither input is proved. This section records what
the identities give.

**(i) Density.** Theorem 15 gives `‖Δ‖_F² ≥ 32(N - 1)` when `4 ∣ N`:
- The anti-diagonals `a + a' = c` with `c ≠ 0` divide the entries off the diagonal into `N - 1`
  classes.
- Each class has a nonzero entry `Δ(a, a')` and its mirror `Δ(a', a)`, with `a ≠ a'`.
- Each nonzero entry has `|Δ| ≥ 4`, because `4` divides each entry.

This bound is about `N` times too small for (i). Lean checks the nonzero entries, but not the
count. The missing step concerns pair energies:
- The value of `Δ` in the character basis at `(u, u')` is a fixed affine function of
  `Σ_w W(u,w)²·W(u',w)²`. This uses the computation of ⟨1⟩1 with two characters.
- By Parseval, (i) says that these pair energies differ from the value of condition (★) for a
  positive fraction of the pairs `(u, u')`.
- The argument modulo 3 controls only `u = u'`. There `z⁴ ≡ z²` and Parseval fix the residue.
  For `u ≠ u'` no residue is fixed.

**(ii) Fast directions.** Since `G ⪰ 0`, `μ ≤ N`, and `μ` near `N` means that the difference table
is nearly singular on the vectors with sum 0. At a character the quadratic form is about `Q(u)/N`,
with `Q(u) = Σ_w W(u,w)⁴/N - 2N²`. Here `W(u, ·)` is the Walsh spectrum of the component
`u ∘ P⁻¹` of the inverse permutation. So a fast character is a component of `P⁻¹` with a nearly
flat Walsh spectrum, `Σ_w W⁴ ≈ N³`.
- For an APN permutation, `Σ_{u≠0} Q(u) = N·tr Δ = 0`. With `Q(u) ≡ -1 (mod 3)`, some `Q(u)` is
  negative and some is positive. So each APN permutation in even dimension has a slightly fast
  and a slightly slow character direction. The sizes are not forced.
- Values of `W` in `4ℤ` near `±√N` are available in both parities, up to a relative error of
  order `1/√N`. So nearly flat spectra are not an even-dimension phenomenon in the arithmetic
  sense. The specific feature of even dimension is statement 1 of Theorem 15: every `Q(u)` is
  nonzero.

**Open.** Both inputs need information beyond residues modulo 3. For (i), it is the distribution
of the pair energies. For (ii), it is a bound on the flatness of the components of `P⁻¹`. Each
is a statement about the Walsh spectrum of one permutation, and each is weaker than the claim
that `√N + 2` is optimal.

## Theorem 17. The third moment

**Why second-order arguments stop at Theorem 16.** Several tools give the same result for `Δ`
and `-Δ`: expectations of quadratic forms, concentration inequalities, Frobenius norms and even
moments. But `-Δ`
swaps the slow and the fast directions. The only one-sided facts in Theorem 16 are `tr Δ ≥ 0` and
`G ⪰ 0`. Theorem 16 is tight for these quantities. Take a spectrum with trace 0, with the value `Λ`
many times and the value `-μ` a few times. It has `‖Δ‖_F² ≈ NΛμ`. So a lower bound on `Λ` alone needs
an input that changes sign with `Δ`. The simplest one is the third moment.

**Theorem 17.** If one step contracts by `c` and `Λ = N²c - N`, then `tr(Δ³) ≤ Λ·‖Δ‖_F²` on the
nonzero differences. So `Λ ≥ tr(Δ³)/‖Δ‖_F²` when `tr(Δ³) > 0`.

⟨1⟩1. `ΛΠ - Δ` and `Δ²` are positive semidefinite.
  PROOF: The first is Theorem 16, ⟨1⟩1. The second is `ΔᵀΔ`, because `Δ` is symmetric.

⟨1⟩2. Q.E.D.
  PROOF: `tr((ΛΠ - Δ)Δ²) ≥ 0`, and `ΠΔ = Δ`. So `Λ·tr(Δ²) - tr(Δ³) ≥ 0`.

In eigenvalues: `Σλ³ ≤ Λ·Σ_{λ>0} λ² ≤ Λ·Σλ²`. Negative eigenvalues give negative cubes.

**What `tr(Δ³)` counts.** `tr(Δ³) = Σ Δ(a,b)·Δ(b,d)·Δ(d,a)` over nonzero `a, b, d`. On the vectors
with sum 0, `G = N·I + Δ`. So `tr(Δ³)` is a fixed combination of `tr(G³)`, `tr(G²)`, `tr(G)` and
`N`. Here `tr(Gᵏ)` counts the closed chains of `2k` differential pairs: `a₁ → b₁ ← a₂ → b₂ ← …`.
So the sign of `tr(Δ³)` compares the number of closed hexagons of the difference table with the
value of condition (★). In the character basis, `tr(Δ³)` is a cubic form in the pair energies
`Σ_w W(u,w)²·W(u',w)²` (see the section on density).

**What the arithmetic modulo 3 gives.** For a matrix over a field of characteristic 3,
`tr(A³) = (tr A)³`. With `z³ ≡ z (mod 3)`, `tr(Δ³) ≡ tr Δ (mod 3)`. For an APN permutation this
residue is 0. A residue does not determine a sign, so Theorem 15 does not decide the sign of
`tr(Δ³)`. The sign needs the sizes of the pair energies, not their residues.

**A consistency check (support only, not proof).** The spectra of the inverse map computed
earlier give these values:

| `n` | `Λ` | `tr(Δ³)` | `‖Δ‖_F²` | `tr(Δ³)/‖Δ‖_F²` |
|---|---:|---:|---:|---:|
| 4 | 20 | 32640 | 2400 | 13.6 |
| 6 | 36 | about 556000 | about 30200 | about 18.4 |

For the inverse map the third moment is positive, and Theorem 17 recovers about half of `Λ`.

**Open.** Is `tr(Δ³) ≥ c·N^{5/2}` for each permutation in even dimension? With density (i), this
gives `Λ ≥ c'√N` without the input (ii) on fast directions.

## Theorem 18. The power family

Let `G = Δ + NΠ` be the Gram matrix on the vectors with sum 0, where `Π` is the projection onto
them. Then `G ⪰ 0`, because its quadratic form is `N²` times the squared norm after one step.

**Theorem 18.** If one step contracts by `c` and `N ≥ 3`, then for each `k ≥ 0`:
1. `tr(Δ·G^{k+1}) ≤ Λ·tr(G^{k+1})`, with `Λ = N²c - N`.
2. `tr(G^{k+2}) ≤ N²c·tr(G^{k+1})`.
3. `tr(Δ·G^k) = Σ_{j+i=k} C(k, j)·N^i·tr(Δ^{j+1})`.

⟨1⟩1. Statement 1.
  PROOF: `ΛΠ - Δ ⪰ 0` (Theorem 16, ⟨1⟩1) and `G^{k+1} ⪰ 0`. So the trace of their product is at
  least 0. Also `ΠG^{k+1} = G^{k+1}`.

⟨1⟩2. Statement 2.
  PROOF: `tr(G^{k+2}) = tr(Δ·G^{k+1}) + N·tr(G^{k+1})`. Use ⟨1⟩1.

⟨1⟩3. Statement 3.
  PROOF: `ΔΠ = ΠΔ = Δ`, so `Δ` and `NΠ` commute. Expand `(Δ + NΠ)^k` by the binomial theorem.
  `Δ^{j+1}Π^i = Δ^{j+1}`.

⟨1⟩4. Q.E.D.

**The limit.** By the Cauchy–Schwarz inequality for traces, `tr(G^{k+1})/tr(G^k)` does not
decrease in `k`. Its limit is the largest eigenvalue of `G`, that is `N²σ²`. So statement 2 is
sharp as `k → ∞`. Lean does not check the limit. The bound at `k` uses the counts `tr(G^k)` of
closed chains of `2k` differential pairs. To see `Λ` of the order `√N`, the ratio must resolve the
relative gap `Λ/N`, so `k` must be of the order `√N·log N`.

**The terms of the expansion.** `tr(G^{k+1}) ≈ N^{k+1}`. So by statement 3 the order `j` adds
about `C(k, j)·tr(Δ^{j+1})/N^{j+1}` to `Λ`. The order `j = 1` is the spread (Theorem 16), and the
order `j = 2` is the third moment (Theorem 17). If each `tr(Δ^{j+1}) ≥ 0`, the order `j = 1` alone
gives `Λ ≳ k·‖Δ‖_F²/N²`. With density `‖Δ‖_F² ≥ ρN²`, this is `Λ ≳ ρk`. So `k ≈ log N` gives
`Λ ≳ ρ·log N`, and `k ≈ √N` gives `Λ ≳ ρ√N`. Negative higher moments, that is fast
directions, can cancel these gains.

**Are the orders `j ≤ log N` within reach?** Not from the constraints that the proofs use so far.
- Theorems 12 and 15 use three facts about the table `W(u,v)²`. The first is Parseval for each
  row and each column. The second is `W ∈ 4ℤ`. The third is the residue of `Σ_v W(u,v)⁴`
  modulo 3. Each fact depends only on the values `W(u,v)²` row by row and column by column.
- Exchange the values at the four corners of a rectangle. At two columns, one row has `x, y`
  and another row has `y, x`. Replace them by `y, x` and `x, y`. This keeps every row and every
  column multiset, so it keeps all three facts. It also keeps `tr Δ`.
- The exchange changes the pair energies `Σ_v W(u,v)²·W(u'',v)²` of the two rows with the other
  rows. These pair energies give `Δ` in the character basis. So the exchange can change
  `‖Δ‖_F²` and the signed counts `tr(Δ^{j+1})` for `j ≥ 1`.
- So the three facts do not decide the density (i) or the sign of `tr(Δ³)`.

The exchanged table need not come from a permutation, and that is the point. The missing
information is what makes a table of values `W(u,v)` a true Walsh table. The simplest such fact
carries signs: the rows of the correlation matrix `C = W/N` are orthonormal,
`Σ_v W(u,v)·W(u',v) = N²·[u = u']`. No argument here uses the signs of `W` yet. A bound on the
orders `j ≤ log N` needs an input at this level.

## Theorem 19. The group law and the rectangle test

The arguments before this section use only facts about the values `W(u,v)²`. Theorem 18 shows
that such facts cannot decide the density or the sign of `tr(Δ³)`. The missing structure is the
group law of the components.

**Theorem 19.**
1. For linear forms `u, u', w`: `Σ_s W(u,s)·W(u',w+s) = |Dual|·W(u+u',w)`.
2. Let `A, B` be sets of nonzero differences with `α` and `β` elements. If one step contracts by
   `c`, then `(K(A,B) - αβ/(N-1))² ≤ c·α(1 - α/(N-1))·β(1 - β/(N-1))`. Here `K(A,B)` is the mass
   of the kernel on `A × B`.

⟨1⟩1. Statement 1.
  PROOF: Expand both Walsh sums. The sum of `χ(s(Px + Py))` over `s` is `|Dual|·[Px = Py]`, and
  `Px = Py` only for `x = y`.

⟨1⟩2. Statement 2.
  PROOF: Test `c` with `f = 1_A - α/(N-1)` on the nonzero differences. Pair `fK` with
  `1_B - β/(N-1)` and apply the Cauchy–Schwarz inequality. The rows and the columns of the kernel
  have sum 1 on the nonzero differences, so the pairing is `K(A,B) - αβ/(N-1)`.

⟨1⟩3. Q.E.D.

**The group law characterizes permutations.** Let `g_u(y) = χ(u(P⁻¹ y))`. Statement 1 is the
Fourier form of `g_u·g_{u'} = g_{u+u'}`. Conversely, let `g_u` be functions with values `±1` with
`g_0 = 1`, `g_u·g_{u'} = g_{u+u'}`, and `g_u` balanced for `u ≠ 0`. For each `y`, the map
`u ↦ g_u(y)` is a character of `Dual`, so it is evaluation at a unique vector `Q(y)`. Each
component of `Q` is balanced, so `Q` is a permutation. Lean checks statement 1, not the converse.

**A filter.** The group law holds in each dimension. In odd dimension, condition (★) gives
`Δ = 0`. So an argument that also holds in odd dimension proves at most `Λ ≥ 0`. A lower bound
that grows with `N` must use the parity of `n` at the level of sizes, not only residues:
- `N ≡ 1 (mod 3)` gives residues only (Theorem 15).
- `2N` is not a square. For `W ∈ 4ℤ` this gives `|W² - 2N| ≥ 16` only. At `n = 6`, `W = 12` gives
  `W² = 144` against `2N = 128`.
- Subspaces of dimension `n/2` exist only for even `n`. They give the certificate of Theorem 13.

**Half-dimensional rectangles.** Let `L, L'` be subspaces with `h = √N` elements each. Let `κ`
be the sum of the difference table over `(L ∖ 0) × (L' ∖ 0)`. Statement 2 gives
`N·σ ≥ h(h+1)/(h-1)·(κ/N - (h-1)/(h+1))`. Write `κ = 2N - (4 - t)h`. Then
`N·σ ≥ √N + t + (2t - 4)/(√N - 1)`.
- The inverse map has `κ ≥ 2N - 2h` on the subfield, so `t = 2`. This is Theorem 13, and Lean
  derives `subspace_bound` from statement 2.
- A rectangle certifies more than the trivial `√N` only if `t > 0`, that is `κ > 2N - 4h`. The
  mean of `κ` is about `N`. So a useful rectangle must carry about twice the mean mass.

This corrects an earlier estimate in this project. A rectangle with `κ = N + εN` for a small
`ε` certifies nothing. The certificate needs `κ ≈ 2N`. Also, random permutations have
`N·σ ≈ 2√N`. So they are not candidates for the minimum, and estimates for random permutations
say nothing about it.

**The second moment is blind.** Choose `L` and `L'` independently and uniformly among the
subspaces with `h` elements. In characteristic 2, two distinct nonzero vectors are independent.
So `Pr[a, a' ∈ L]` depends only on whether `a = a'`:
- `π₁ = (h - 1)/(N - 1) = 1/(h + 1)` for `a = a'`,
- `π₂ = (h - 1)(h - 2)/((N - 1)(N - 2))` for `a ≠ a'`.

Then `E κ = π₁²·N(N - 1)`, about `N - 2h`. With `x = π₁ - π₂` and
`S₂ = Σ_{a,b ≠ 0} D(a,b)²`:

`Var κ = (π₂² - π₁⁴)·N²(N - 1)² + 2π₂x·(N - 1)·N² + x²·S₂`.

Only `S₂` depends on `P`, through the second moment of the difference table. For an APN
permutation, `S₂ = 2N(N - 1)`, and an exact evaluation gives `Var κ ≈ N`:

| `n` | `E κ / N` | `Var κ / N` |
|---|---:|---:|
| 6 | 0.778 | 0.624 |
| 10 | 0.939 | 0.884 |
| 16 | 0.992 | 0.985 |

So the standard deviation is about `√N`. A useful rectangle lies about `√N` standard deviations
above the mean. The second moment is the same for all APN permutations, so it cannot tell the
inverse map from any other permutation.

**Higher moments see the group law.** In general
`E κ^k = Σ Π_i D(a_i, b_i)·φ(rank{a_i})·φ(rank{b_i})`, summed over `k`-tuples of nonzero pairs
`(a_i, b_i)`. Here `φ(r) = Π_{i<r} (h - 2^i)/(N - 2^i)` is the probability that a fixed space of
dimension `r` lies in `L`. Each term is at least 0, so these moments have no sign problem.
- At `k = 3`, a triple with `a₁ + a₂ + a₃ = 0` has rank 2, not 3. Its weight is larger by a
  factor of about `√N`. So the third moment counts the additive triangles
  `Σ D(a₁,b₁)·D(a₂,b₂)·D(a₁+a₂, b₁+b₂)`. These are sums of six points of the graph `Γ_P` with sum
  0. This is the first moment that sees the group law.
- `max κ ≥ (E κ^k)^{1/k}` for each `k`. One rectangle of mass `2N` among about `2^{n²/2}` pairs
  of subspaces dominates `E κ^k` once `k` is of the order `n²/2`. So moments of order up to
  `(log₂ N)²/2` decide whether a useful rectangle exists. The order `k` is the flexible
  parameter.

**Status.** Proved: statements 1 and 2 (Lean), the exact second moment, and the blindness of
the second moment (paper). Open: lower bounds on the rank-weighted counts `E κ^k` for
`3 ≤ k ≲ n²/2`, beginning with the additive triangles at `k = 3`. Such a bound must use that
`dim L = n/2`, by the filter above. Theorem 20 gives a route that needs only bounded orders.

## The exact form of the rectangle counts

Let `L, L'` be subspaces with `h = √N` elements, and let `U, U'` be their annihilators. They also
have `h` elements. Let `κ` be the sum of the table over `(L ∖ 0) × (L' ∖ 0)`. Lean checks two
identities for all sets `A, B`, and for all weights `f, g`:
- `sum_ddt_rect`: `Σ_{a∈A, b∈B} D(a,b)` is the number of pairs `(x, y)` with `y - x ∈ A` and
  `Py - Px ∈ B`.
- `sum_ddt_walsh`: `|Dual|²·Σ f(a)g(b)D(a,b) = Σ_{u,v} f̂(u)·ĝ(v)·W(u,v)²`.

With subspace indicators, these give three forms of `κ`:

`κ = ‖M‖_F² - N = N·Σ_{u∈U∖0, v∈U'∖0} C(u,v)² = Σ_{i≥2} s_i(M)²`.

- `M(c, c') = |c ∩ P⁻¹(c')|` for an `L`-coset `c` and an `L'`-coset `c'`. It is an `h × h`
  table, and each row and each column has the sum `h`.
- `C = W/N` is the orthogonal correlation matrix, so the middle form is the energy of `C` on the
  block `U × U'`.
- `s_i(M) = h·s_i(C_{U×U'}) ≤ h`, because a block of an orthogonal matrix has norm at most 1.
  Lean does not check this form.

In words, `κ/N` is the `χ²` dependence between `x mod L` and `P(x) mod L'`, for `x` uniform.
If these two coarse views are independent, then `κ = 0`. A random table gives `κ/N ≈ 1`.

**Moments.** `U` is a uniform subspace with `h` elements when `L` is. So

`E κ^k = N^k·Σ Π_i C(u_i, v_i)²·φ(rank{u_i})·φ(rank{v_i})`,

summed over the `k`-tuples of nonzero pairs. Only the ranks of the spans enter.

**A small check.** At `n = 4` and `n = 6`, all pairs of half-dimensional subspaces give these
values (support only, not proof). "Bound" is the lower bound on `N·σ` from the best rectangle.

| `n` | map | `N·σ` | best `κ` | bound |
|---|---|---:|---:|---:|
| 4 | `x⁷` (inverse) | 6 | `24 = 2N - 2h` | 6 |
| 6 | `x⁶²` (inverse) | 10 | `112 = 2N - 2h` | 10 |
| 6 | `x⁵` | 16 | 112 | 10 |
| 6 | `x¹¹` | 28 | 132 | 13.2 |

For the inverse map the best rectangle gives `σ` exactly. For `x⁵` and `x¹¹` the slow directions
are not rectangles.

**What controls `κ`.**
1. Statement 2 of Theorem 19 is two-sided. If `N·σ = √N + t`, then each pair has
   `κ/N ≤ 2 - (4 - t)/√N`. So for a near-optimal permutation, a useful rectangle lies exactly at
   the ceiling that near-optimality allows.
2. The mean `≈ N` and the standard deviation `≈ √N` of `κ` depend only on `Σ D(a,b)²`. A useful
   rectangle lies about `√N` standard deviations above the mean, so averaging cannot find it.
3. For a random permutation each pair has `κ/N ≈ 1`. So no argument that holds for all
   bijections can produce a useful rectangle. For example, entropy inequalities fail on random
   permutations. Random permutations have `N·σ ≈ 2√N`, and their slow directions are not
   rectangles.

**The limit of rectangles.** A rectangle certifies `N·σ ≥ √N + t` only if
`χ² ≥ 2 - (4 - t)/√N`. This is a statement at the precision `1/√N`. Inverse theorems of
additive combinatorics, such as Chang's lemma and the Balog–Szemerédi–Gowers theorem, lose
constant or polylogarithmic factors, so they cannot reach it. Also, a rectangle sees only slow
directions with the shape of a subspace. For the inverse map this shape occurs because the
extremal Gauss sums belong to the characters that are trivial on the subfield (Theorem 20). So
this section does not give the main route to the lower bound. Theorem 20 gives a route that works
at a fixed precision.

## Theorem 20. The ladder

The inverse map has an exact spectrum. It shows where the constant 2 comes from, and it suggests
a proof strategy of the type of the Alon–Boppana theorem.

**The inverse map, exactly.** Let `n` be even, `P(x) = x^{N-2}`, `ψ(t) = (-1)^{Tr t}`, and let
`G(χ) = Σ_{t≠0} ψ(t)χ(t)` be the Gauss sum of a multiplicative character `χ`. Then:
1. `Δ(a,a') = 2(ψ(a/a') + ψ(a'/a))` for `a ≠ a'`, and `Δ(a,a) = 8`.
2. The singular values of the difference table on the vectors with sum 0 are `|G(χ) + 2|`,
   one for each nontrivial `χ`.
3. So `N·σ = max_χ |G(χ) + 2| = √N + 2`, and `s = √N + 2cos θ_χ + O(1/√N)`, where `θ_χ` is the
   angle of `G(χ)`.

⟨1⟩1. For `x ∉ {0, a}`, `D_a(x) = 1/x + 1/(x+a) = a/(x² + ax)`. For `x ∈ {0, a}`, `D_a(x) = 1/a`.
  PROOF: Direct computation, with `0⁻¹ = 0`.

⟨1⟩2. For `a ≠ a'`, the equation `a/(x² + ax) = a'/(y² + a'y)` has exactly `N - 4` solutions
with `x ∉ {0, a}` and `y ∉ {0, a'}`.
  PROOF: Clear the denominators: `a(y² + a'y) = a'(x² + ax)`. Put `z = √a·y + √a'·x`. In
  characteristic 2 the equation is `z² = aa'(x + y)`. The map `(x, y) ↦ (z, x + y)` is linear,
  and it is bijective because `a ≠ a'`. So the equation has exactly `N` solutions. A solution
  with `x ∈ {0, a}` has `a y² + aa' y = 0`, so `y ∈ {0, a'}`. The same holds with the roles
  exchanged. So exactly 4 solutions are excluded.

⟨1⟩3. Statement 1.
  PROOF: `G(a,a')` counts the pairs `(x, y)` with `D_a(x) = D_{a'}(y)`. ⟨1⟩2 gives `N - 4` pairs
  of regular points. A special `x` has the value `1/a`. Two regular `y` have this value exactly
  when `y² + a'y = aa'` is solvable, that is when `Tr(a/a') = 0`. This gives 4 pairs. The case of
  a special `y` is symmetric, and `1/a ≠ 1/a'`. So `G(a,a') = N - 4 + 4[Tr(a/a') = 0] +
  4[Tr(a'/a) = 0]`, which is statement 1. Each row has one entry 4 and otherwise entries 0 and 2,
  so `Σ_b D(a,b)² = 2N + 8`.

⟨1⟩4. Statement 2.
  PROOF: `Δ(a,a')` depends only on `a/a'`, so the multiplicative characters diagonalize `Δ`. The
  constant vector is the trivial character. At `χ ≠ 1`, the eigenvalue is
  `2(G(χ) + G(χ̄)) - 4 + 8`, because the term `t = 1` of the sum is `4ψ(1) = 4` for even `n`. In
  characteristic 2, `G(χ̄)` is the conjugate of `G(χ)`. So the eigenvalue is `4 Re G(χ) + 4`.
  With `|G(χ)|² = N`, the squared singular value is `N + 4 + 4 Re G(χ) = |G(χ) + 2|²`.

⟨1⟩5. Q.E.D.
  PROOF: Theorem 13 gives `N·σ = √N + 2`. So some `G(χ)` equals `√N`. The characters that are
  trivial on the subfield with `√N` elements have the real Gauss sums `±√N`, by the
  semiprimitive case of Stickelberger's theorem.

Numerical check (support only): statements 1 and 2 hold at `n = 4` and `n = 6`.

So the constant 2 is the weight of the defect, the entry 4 in each row. The term `2cos θ` measures
how well the defect lines up with a part that is `√N` times an orthogonal matrix. The angles
`θ_χ` spread over the circle, so some angle is near 0.

**The twist matrix.** Assume condition (★ₑ) with the permutation `π`. Put
`T(a,a') = (H(a, π a') + H(a', π a))/2` on the nonzero differences. The quadratic form of `T` is
the cross term `⟨fH, f∘π⁻¹⟩` of Theorem 14. The twist number is
`τ = Σ_{a,a'≠0} H(a, π a')·H(a', π a)`. It is the trace of `(H·Rᵀ)²`, a count of closed walks of
length 2.

**Theorem 20.** Assume condition (★ₑ) and `N ≥ 3`. Let `λ` be the largest eigenvalue of `T` on
the vectors with sum 0. Then:
1. `N²σ² = N + 4 + 4λ`. In matrix form: one step contracts by `c` exactly when `γ·proj - T` is
   positive semidefinite, with `N²c = N + 4 + 4γ`.
2. `H·Rᵀ` is `√N` times an orthogonal matrix on the vectors with sum 0, and `T ≥ -√N` there.
3. On the vectors with sum 0, `tr T = N` and `tr T² = ((N - 1)² + τ)/2 - 1`.
4. **The ladder.** If one step contracts by `c`, then `tr((T + √N)·Zᴴ·(γ - T)·Z) ≥ 0` for each
   matrix `Z`.
5. **The first rung.** `((N - 1)² + τ)/2 - 1 + N√N ≤ γ·(N + √N(N - 2))`. So if
   `τ ≥ -K·N√N` with `K ≥ 0` and `N ≥ 4`, then `N²σ² ≥ N + 2√N + 4 - 2K`.

⟨1⟩1. Statement 1.
  PROOF: The exact formula of Theorem 14 gives `N²‖fM‖² = (N + 4)‖f‖² + 4⟨Tf, f⟩` for `f` with
  sum 0. The projection keeps the quadratic form of `T`, because the rows of `T + J/(N - 1)` have
  sum 0.

⟨1⟩2. Statement 2.
  PROOF: The rows of `H·Rᵀ` are the rows of `H` with the columns permuted. So
  `(H·Rᵀ)(H·Rᵀ)ᵀ = H·Hᵀ = N·I - J`. The Cauchy–Schwarz inequality and `‖fH‖² = N‖f‖²` give
  `⟨Tf, f⟩ ≥ -√N‖f‖²`.

⟨1⟩3. Statement 3.
  PROOF: `H(a, π a) = 1`, and the rows and the columns of `H` have sum `-1` on the nonzero
  differences. Each row of `H` has the squared norm `N - 1`. Expand the traces of `T + J/(N - 1)`
  and its square with these sums.

⟨1⟩4. Statement 4.
  PROOF: By ⟨1⟩2, `T + √N·proj` is positive semidefinite. By statement 1, so is
  `γ·proj - T`, and then so is `Zᴴ(γ·proj - T)Z`. The trace of a product of two positive
  semidefinite matrices is at least 0.

⟨1⟩5. Statement 5.
  PROOF: Take `Z = 1` in statement 4. Expand the trace with statement 3 and `tr proj = N - 2`.
  For the second form, write `s = √N ≥ 2`. The difference of the two sides is
  `(s³ - 1 + Ks(s - 2))/2 + (τ + K·N√N)/2 ≥ 0`.

⟨1⟩6. Q.E.D.

Lean checks all five statements: `contracts_iff_twist`, `sum_hmat_comp_mul`, `neg_le_cross`,
`trace_twistM`, `trace_twistM_mul_self`, `ladder`, `rung` and `rung_of_twist`.

**The inverse map.** `H(a, 1/a') = ψ(a'/a)` for `a ≠ a'`, by ⟨1⟩3 of the first part. So
`τ = (N - 1)·Kl(1)`, with the Kloosterman sum `Kl(1) = Σ_{t≠0} ψ(t + 1/t)`. The values are `-1`,
`-9` and `31` at `n = 4, 6, 8`. The Weil bound `|Kl(1)| ≤ 2√N` gives `K < 2`. So the first rung
gives `N·σ ≥ √N + 1 - O(1/√N)` for the inverse map, from `τ` alone. Lean does not check this
evaluation.

**Why the ladder can reach 2 (paper).** Let `V = Rᵀ·H/√N` on the vectors with sum 0. By statement
2, `V` is orthogonal, so its eigenvalues are `e^{iθ}`, and `T = √N·(V + Vᵀ)/2`. Then:
- `N·σ = max_θ |√N e^{iθ} + 2|` over the eigenvalues of `V`, by statement 1. This sharpens
  Theorem 14: `N·σ = √(N + 4 + 4√N cos θ₀)`, where `θ₀` is the eigenangle nearest to 0.
- `N·σ ≥ √N + 2cos δ - O(1/√N)` exactly when `V` has an eigenangle within `δ` of 0. For a fixed
  `δ` this is an arc of fixed size, so the traces `Re tr V^k = tr T_k(T/√N)` with small `k`
  decide it. Here `T_k` is the Chebyshev polynomial.
- With `Z = q(T)` for a polynomial `q`, statement 4 says `Σ (t + √N)(γ - t)q(t)² ≥ 0` over the
  spectrum. By the theorem of Lukács, these are all the constraints of this type. Suppose that
  `Re tr V^k = o(N)` for `1 ≤ k ≤ 2K`, so the low moments of the angles are those of the uniform
  law. Then the best `q` of degree `K - 1` is the Radau polynomial of the arcsine law. Its largest
  node is `cos(π/(2K + 1))`. This gives `N·σ ≥ √N + 2cos(π/(2K + 1)) - o(1)`.
- `K = 1` gives `√N + 1`, the first rung. `K = 2` gives `√N + 1.618`, and `K = 3` gives
  `√N + 1.802`. The ladder tends to `√N + 2`. Nilli's proof of the Alon–Boppana bound has the
  same form, `2√(d - 1)·cos(π/(r + 1))`.
- Conversely, suppose that `V` has no eigenangle within `δ` of 0. A minorant of Beurling–Selberg
  type of degree about `π/δ` shows that some `k ≲ π/δ` has `|Re tr V^k| ≳ δN`. So a gap below
  `√N + 2` forces a strong bias in a count of short closed walks.
- **Parity.** `V` acts on a space of the even dimension `N - 2`. If `det V = -1`, then `V` has the
  eigenvalue 1, so an aligned vector exists, and `N·σ = √N + 2` exactly.

**The inverse theorem, reformulated.** Inside condition (★ₑ): if `N·σ ≤ √N + 2cos δ`, then a
count of closed walks of length at most `C/δ` in `H·Rᵀ` is biased by about `δN`. The lowest
rung asks for a strong negative twist. `τ ≈ -(N - 1)²` means `D(a, π a') + D(a', π a) = 2` for
most pairs, a skew shape like a skew Hadamard matrix. Only such shapes allow `N·σ ≈ √N`.

**Status.**
- Proved in Lean: statements 1 to 5.
- Proved on paper: the exact spectrum of the inverse map, and `τ = (N - 1)Kl(1)` for it.
- Open (A), the no-bias lemma: a permutation with condition (★ₑ) has `τ ≥ -K·N√N` for a fixed
  `K < 3/2`, and similar bounds for longer walks. The natural tool is the sign information that
  the Gram matrix does not see: the double Fourier transform of `D` is `W² ≥ 0`.
- Open (B), outside condition (★ₑ): see the next section. A proof must use information beyond
  the Gram matrix.

## The block picture and the levels of information

This section restates the problem in terms of its basic object. It sorts the results of this
project by the information that they use.

**Blocks.** Let `P(0) = 0` and `Q = P⁻¹`. Each affine plane `F'` of output values pulls back to a
block `X = Q(F')` of 4 inputs. There are `N(N - 1)(N - 2)/24` blocks, and each 3 inputs lie in
exactly one block. So the blocks form a Steiner quadruple system `𝒬`. It is a copy of the system
`𝒜` of affine planes, carried over by `P`. A block has three pairings into two pairs. Its sum
`s(X) = Σ_{x∈X} x` is a second derivative of `Q`. The blocks with `s = 0` are the affine planes
of `P`.

**Lines.** For `s(X) = s ≠ 0`, the three pairings give the pair differences `{d, d + s}`. Their
images in `V/⟨s⟩` lie on a line of the projective space `PG(V/⟨s⟩)`, of dimension `n - 2`. Let
`f_s(p)` be the number of blocks with sum `s` whose line contains `p`. Then for `a ≠ a'` with
`a + a' = s`:

`Δ(a, a') = 4·f_s(ā) - N`.

So each anti-diagonal of `Δ` is the coverage count of a family of lines. Condition (★) says
that each family covers each point exactly `N/4` times. In even dimension `PG(n - 2, 2)` has
`2^{n-1} - 1 ≡ 1 (mod 3)` points, lines have 3 points, and `N/4 ≢ 0 (mod 3)`. So no family
covers its points uniformly. This is Theorem 15, statement 2, in geometric form, and the rotation
of pairings in its proof is the cyclic order of the 3 points of a line. The argument holds for
each Steiner quadruple system on `𝔽₂ⁿ`, not only for those that come from a permutation. Lean
checks the counting form, not the line identity. The count modulo 3 holds for each system, but
its link to `Δ` needs the 4-cycle property of the outputs (see "Two 1-factorizations"). So the
levels table puts statement 2 at the level L3. Numerical check (support only): the identity
holds at `n = 4` for the inverse map and for a random permutation.

**The inverse map.** Its affine planes are the `𝔽₄`-lines `a·𝔽₄`, so their directions form a
spread: each nonzero vector lies in exactly one of them. Spreads of planes exist only for even
`n`.

**Rigidity (paper).** Write `D - J = H + 2E` on the nonzero differences, with `H` the `±1` sign
pattern and `E ≥ 0`. Assume `H·Hᵀ = N·I - J`.
- The columns of `H` have the sums `1 - 2e'_b`, where `e'_b` counts the entries 4 or more in the
  column `b`. Also `‖Hᵀ1‖² = N - 1`. So each `e'_b` is 0 or 1, and no entry exceeds 4.
- `HᵀH` has the same spectrum as `H·Hᵀ`, so `HᵀH = N·I - (N - 1)uuᵀ` with `u = Hᵀ1/√(N - 1)`.
  With `k` entries 4 in all and `e_a` in the row `a`, this gives `Σ_a e_a² = k(N - k)`.
- So `k = 0`, which is condition (★), or `k ≥ 3N/4`. The case `k = N - 1` forces one entry 4 in
  each row and each column, which is condition (★ₑ).

So condition (★ₑ) is the cheapest table whose sign part is orthogonal. In block terms, the
directions of the affine planes of `P` form a spread.

**The levels of information.**

| level | information | results that use only this level |
|---|---|---|
| L0 | residues modulo 3 | Theorem 12, Theorem 15 statement 1 |
| L1 | pairs: the Gram matrix, integrality, `G ⪰ 0`, row sums | Theorems 4, 9, 14, 16 to 18, 20, rigidity |
| L2 | triples: each 3 inputs lie in exactly one block | none |
| L3 | the blocks form a copy of `𝒜`, so affine 3-spaces are subsystems (the group law) | Theorem 15 statement 2 (rotation), Theorem 19 statement 2 (rectangles) |

Integer matrices with the Gram constraints reach `N + O(1)` (Theorem 9 and the search there).
So no lemma at the levels L0 and L1 can give a lower bound of the order `√N`. The only certificate
of `√N + 2` so far is the subfield rectangle of the inverse map. It uses the level L3: the
subfield is a subsystem of `𝒜` and of `𝒬` at the same time.

**Two partial results on stability (paper).**
- Far from orthogonality: `spread_le` with `μ = N` gives `N²σ² ≥ N + ‖Δ‖_F² / (N(N - 2) + tr Δ)`.
  So `‖Δ‖_F² ≳ 4N^{5/2}` already gives `N·σ ≥ √N + 2`. This covers random permutations and the
  APN permutation at `n = 6` (`‖Δ‖_F² = 112N²`).
- Inside condition (★ₑ), the twist is the density. `Δ = 4I + 2(K + Kᵀ)` with `K = H·Rᵀ`, so the
  off-diagonal entries of `Δ` are 0 exactly on the skew pairs. The row twist is
  `τ_a = 2z_a - (N - 3)`, where `z_a` counts the nonzero off-diagonal entries of the row `a`.
  The local first rung at the row `a` gives `N·σ ≥ √N + 2z_a/N - O(1/√N)`. One row of density
  `ρ` gives `√N + 2ρ`. The inverse map has the density `1/2 + Kl(1)/(2N)` in each row.

**Two 1-factorizations.** The pairs of inputs with the difference `a` form a perfect matching
`F_a` of the complete graph on `V`. The matchings `F_a` form a 1-factorization of `K_N`. The pairs
with the output difference `b` form a second 1-factorization `F'_b`. Then

`D(a, b) = 2·|F_a ∩ F'_b|`,

and `N·σ` is the second singular value of `D`. Each 1-factorization `F'` gives a matrix `D` with
even entries and row sums `N`, and `G = D·Dᵀ ⪰ 0`. So the levels L0 and L1 hold for each `F'`. A
permutation gives a special `F'`: the union of any two of its matchings is a union of 4-cycles,
the affine planes of the outputs. The rotation of Theorem 15 needs exactly this property. Let
`{x₁, x₂}` and `{x₃, x₄}` lie in one matching `F'_b`. The 4-cycle of `F'_b ∪ F'_c` through
`{x₁, x₂}`, where `{x₁, x₃} ∈ F'_c`, then shows `{x₂, x₄} ∈ F'_c`.

**Experiments** (support only, not proof).
1. Steiner quadruple systems. The quantity `Λ = λ_max(4f - N)` is defined for each Steiner
   quadruple system on `𝔽₂ⁿ`. A local search moved between systems by relabeling two points or by
   replacing an 8-point subsystem. At `n = 4`, systems that are not copies of `𝒜` reached only
   `Λ ≥ 20 = 4√N + 4`, the value of the inverse map. At `n = 6`, 600 neighbors of the inverse map
   had `Λ ≥ 36`, its value. Many of these systems violate `G ⪰ 0`, so they are not good models.
2. Permutations at `n = 6`. Annealing by transpositions keeps the inverse map at `N·σ = 10` and
   `‖Δ‖_F² = 7.4N²`, for both objectives. From random starts it stalls near `N·σ ≈ 18`. The
   landscape is rough, so these runs do not bound the minimum.
3. General second 1-factorizations at `n = 4`. A SAT solver finds a 1-factorization `F'` of
   `K_16` with `D·Dᵀ = N(I + J)` on the nonzero differences. So condition (★) holds, and
   `N·σ = 4 = √N`. No two matchings of this `F'` form 4-cycles. Annealing had missed it: its best
   was `N·σ ≈ 6.1`.

4. Walsh-square tables at `n = 4`. These are the even nonnegative tables with row and column
   sums `N` whose double Walsh transform is `W²` with `W ∈ 4ℤ`. The mod-3 proof of Theorem 12
   holds for them. A constraint solver found the feasible set hard to reach directly. Inside the
   tables with the symmetry `D(λa, λᵈb) = D(a, b)` of the power maps, an exhaustive enumeration
   finds 1410 such tables. Most of them come from no permutation. The smallest `N·σ` among them
   is 6 = `√N + 2`, the inverse map. The others have `N·σ ≥ 8`.

**Consequence.** Experiments 3 and 4 locate the bound. Without the 4-cycle property of
the output 1-factorization, even dimension allows the optimum `√N`. So each proof of a lower
bound above `√N` must use the group law of the outputs, the level L3. Experiment 4 suggests that
its Fourier shadow may suffice: the condition that `D̂ = W²` with `W ∈ 4ℤ`, without the signs of
`W`. This is evidence from one symmetric class at one size only. Experiment 1 pointed to L2,
but its models fail `G ⪰ 0`, so it did not test the right relaxation. The rotation of pairings
is the L3 tool found so far. It turns the 4-cycle property into the line structure of each
anti-diagonal: `f_s` is a sum of lines.

**Next steps.**
- Make the rotation quantitative. Each anti-diagonal of `Δ` is a line cover of `PG(n - 2, 2)`,
  and the covers of different anti-diagonals come from the blocks of one copy of `𝒜`. The
  question is whether coupled line covers can all be nearly uniform in the spectral sense.
- The lines on one anti-diagonal alone allow deviations of size O(1). So the coupling between
  anti-diagonals must carry the bound. The blocks of an affine 3-space of outputs give the
  simplest coupled configuration: 14 blocks in 7 parallel classes.

## A proof attempt: the canonical defect

**The decomposition.** Translate the outputs so that `P(0) = 0`. For each `a`, the inputs
`x ∈ {0, a}` give the output difference `P(a)`, so `D(a, P(a)) ≥ 2`. On the nonzero differences

`D - J = A + 2Π`, with `Π(a, b) = [b = P(a)]` and `A = D° - J`,

where `D°` counts only the solutions `x ∉ {0, a}`. Let `S` be the symmetric part of `A·Πᵀ`, so
`S(a, a') = (D°(a, P a') + D°(a', P a))/2 - 1`. Let `Δ_A = A·Aᵀ - (N·I - J)`. Then, on the vectors
with sum 0:
1. `N²σ² = N + 4 + λ_max(Δ_A + 4S)`, exactly.
2. `N·σ ≥ 2 + λ_max(S)`.

⟨1⟩1. Statement 1.
  PROOF: `(A + 2Π)(A + 2Π)ᵀ = A·Aᵀ + 2(A·Πᵀ + Π·Aᵀ) + 4I`, and `J` vanishes on the vectors with
  sum 0. The rows and the columns of `A` have sum `-1`, so `A` keeps that subspace.
⟨1⟩2. Statement 2.
  PROOF: For a unit vector `f` with sum 0, `N·σ ≥ ⟨fM, fΠ⟩ = ⟨f, (A·Πᵀ) f⟩ + 2`, by the
  Cauchy–Schwarz inequality, because `‖fΠ‖ = 1`.
⟨1⟩3. Q.E.D.

Condition (★ₑ) is the case `Δ_A = 0`. Then the permutation `R` of Theorem 14 is `Π` itself, and
`S` is the twist matrix `T` of Theorem 20. So
the defect of the inverse map is not special: each permutation has the same defect `2Π`. What
differs is whether `A` is `√N` times an orthogonal matrix.

**Base points.** Each translate `P_c(x) = P(x + c) + P(c)` has the same table `D` and its own
defect `Π_c`, which comes from the solutions `x ∈ {c, c + a}`. So statement 2 gives
`N·σ ≥ 2 + max_c λ_max(S_c)`. Also `Σ_c Π_c = D`, so the average over `c` gives only the trivial
bound. The base point matters.

**Conjecture 21.** In even dimension, each permutation has `max_c λ_max(S_c) ≥ √N` on the vectors
with sum 0. With statement 2 this gives `N·σ ≥ √N + 2`, and the inverse map has equality at
`c = 0`.

Evidence (support only, not proof):
- The inverse map has `λ_max(S_0) = √N` exactly at `n = 4, 6`.
- The version with `c = 0` only is false: a random permutation at `n = 4` has
  `λ_max(S_0) = 0.88√N`. Its bound comes from `Δ_A` instead (`N·σ = 8.3`).
- With the maximum over `c`: 600 random permutations at `n = 4` give at least `1.067√N`, and 40
  at `n = 6` give at least `1.92√N`. Six annealing runs at `n = 4` that minimize
  `max_c λ_max(S_c)` all end at exactly `√N`, in the class of the inverse map.
- In odd dimension the conjecture fails, as it must: crooked maps have `N·σ = √N`, so
  `λ_max(S_c) ≤ √N - 2`.

**The precision principle.** The trivial bound `√N` is exact, and the target exceeds it by a
relative `O(1/√N)`. An argument that averages over the spectrum must therefore resolve the
spectrum to a relative precision of `1/√N`. For moments this needs orders of about `√N`.
Statement 1 avoids this when `Δ_A` is small: then `N·σ ≈ √N + 2λ_max(S)/√N`, and only a fixed
relative precision for `λ_max(S)` is needed. Statement 2 avoids `Δ_A` but needs `λ_max(S_c) ≥ √N`
exactly. So the gap has two equivalent faces:
- (G1) the edge of `S_c` at full precision for one base point `c` (Conjecture 21), or
- (G2) the edge of `S` at a fixed relative precision, together with
  `⟨f, Δ_A f⟩ ≥ -o(√N)` at the edge vectors. In the examples `Δ_A` is 0 there (the inverse map)
  or large and positive (APN: 101; random: 250 at `n = 6`).

**Where to attack.** `Σ_c Y_c = D·Dᵀ`, with `Y_c(a, a') = D(a, P_c(a'))`, which counts the blocks
through the base point `c`. Conjecture 21 asks for a base point whose blocks concentrate the
aligned structure. For the inverse map this base point is 0, and the structure is the
multiplicative characters that are trivial on the subfield. A proof needs a reason why some base
point sees an aligned vector. One candidate is a variant of the rotation of pairings that acts on
the blocks through a fixed point.

### The nonlinearity graph

Fix a base point `c` and write `E_c = (D - 2Π_c)/2`. Its entries are integers at least 0. Let
`F_c(a, a') = E_c(a, P_c(a'))` and `G_c = F_c + F_cᵀ`, indexed by the nonzero differences. Then:
- `S_c = G_c - J`, so `S_c` and `G_c` agree on the vectors with sum 0.
- `F_c(a, a')` counts the blocks through `c` and `c + a'` with a pairing
  `{c, c + a'} | {x, x + a}`.
- Each row and each column of `F_c` has sum `(N - 2)/2`. So `G_c` is an `(N - 2)`-regular
  multigraph on the `N - 1` nonzero differences.

Each block `{c, c + d₁, c + d₂, c + d₃}` through `c` adds the three edges `d_i — d_j + d_k`. If
the block is also an affine plane of the inputs, then `d_j + d_k = d_i`, and the edge is a loop.
So `G_c` records how far `P_c` is from linear on the lines of the input. Conjecture 21 says that
some base point has a graph whose second eigenvalue is at least `√N`.

**Dense sets.** Let `n` be even and `q = √N`. Suppose that a base point `c` and a set `U` of
`q - 1` nonzero differences satisfy `Σ_{a, a' ∈ U} F_c(a, a') ≥ (q - 1)²`. Then `N·σ ≥ √N + 2`,
for each permutation. In the graph, `U` carries twice its expected number of edges.

PROOF: The sum of `D` over `U × P_c(U)` is `2·Σ_{U×U} F_c + 2(q - 1) ≥ 2q(q - 1)`. Statement 2
of Theorem 19 with `A = U` and `B = P_c(U)` gives `N·σ ≥ q + 2` at this mass. Equivalently, the
test vector `1_U - (q - 1)/(N - 1)` has the Rayleigh quotient `q` for `G_c`.

So this criterion is the rectangle test of Theorem 19 with sets in place of subspaces. The base
point chooses the partner set `P_c(U)`. A block of ones of size `u` gives the Rayleigh quotient
`u·N/(N - 1 - u)` for `G_c`, so `q - 1` is the smallest size that reaches `q`. Theorem 13, ⟨1⟩1,
is the case `U = 𝔽_q^*` and `c = 0`.

For the inverse map at `c = 0`, the set `U = 𝔽_q^*` is such a dense set, and so is each of its
multiplicative cosets. For `a, a' ∈ 𝔽_q^*`, the equation `1/x + 1/(x + a) = 1/a'` becomes
`x² + ax + aa' = 0`. It has a root because the absolute trace of `a'/a ∈ 𝔽_q` is 0. The check
at `n = 6` agrees: `F_0` is 1 on `U × U`, and each row outside `U` meets `U` in `(q - 2)/2`
ones.

### The tight case

**Proposition 22.** Suppose that `Δ_A = 0` at the base point `c` (condition (★ₑ) with `R = Π_c`).
Then:
1. `E_c` takes only the values 0 and 1. It is the incidence matrix of a symmetric
   `2-(N - 1, N/2 - 1, N/4 - 1)` design, with the differences as points and the output values
   as blocks. These are the parameters of the points and hyperplanes of `PG(n - 1, 2)`.
2. `N·σ = √N + 2` if and only if `G_c` has the eigenvalue `q` on the vectors with sum 0.
   Each dense set `U` gives such an eigenvector.

⟨1⟩1. Statement 1.
  PROOF: The diagonal of `A·Aᵀ = N·I - J` is `N - 1`, and `A` has `N - 1` odd entries in each
  row. So each entry of `A = 2E_c - J` is `±1`. The rows of `E_c` have sum `k = (N - 2)/2`. So
  `A·Aᵀ = 4E_cE_cᵀ - (N - 3)J`, and `E_cE_cᵀ = (N/4)I + ((N - 4)/4)J`.
⟨1⟩2. Statement 2.
  PROOF: On the vectors with sum 0, `A·Π_cᵀ = 2F_c` is `q` times an orthogonal matrix `O`. So
  `λ_max(G_c) ≤ q` there, with equality if and only if `O` has a fixed vector. Theorem 20 ("Why the ladder can
  reach 2") gives `N·σ = max |q·ω + 2|` over the eigenvalues `ω` of `O`, and this equals `q + 2` exactly when
  `ω = 1` occurs. A set `U` gives the Rayleigh quotient `q`. Because `q` is the maximum, `f` is
  an eigenvector.
⟨1⟩3. Q.E.D.

In the design of `PG(n - 1, 2)`, the model for `U` is the set of points of a subspace `W` of
dimension `n/2`. The `q - 1` hyperplanes that contain `W` are the blocks that contain all of
`U`. For the inverse map, `E_0(a, b) = [Tr(1/(ab)) = 0]`. This is the design of `PG(n - 1, 2)`,
moved by the inversion of the points.

If also `D(a, P_c(a)) = 4` for each `a`, then `P_c` is linear on a spread of 2-dimensional
subspaces. The four solutions `{0, a, x, x + a}` form a subspace `L_a` with `P_c(L_a)` a
subspace. Each `a' ∈ L_a` has `L_{a'} = L_a`. The inverse map has this property, and its
spread consists of the `𝔽₄`-lines.

**The complete picture at `n = 4`.** All spreads of `𝔽₂⁴` are equivalent. So, up to linear
equivalence, a permutation with `D(a, P(a)) = 4` for each `a` is one of the 933 120 maps that
take the `𝔽₄`-lines linearly to `𝔽₄`-lines. Of these, 12 960 have all other entries at most 2:
- 2 160 satisfy (★ₑ). All have `N·σ = 6 = √N + 2`. In a sample of 63, the eigenspace of `q` is
  exactly the space of functions that are constant on the spread lines (dimension 4).
- 10 800 do not satisfy (★ₑ). All have `N·σ = 7.21` and `λ_max(S_0) = q` exactly
  (multiplicity 3).

So at `n = 4`, Conjecture 21 holds in the tight case, and every member of this family attains
it exactly.

### What the gap now looks like

A dense set is a structural witness. It cannot be the whole proof. The next argument is a
heuristic, not a proof, and it repeats item 3 of "What controls `κ`" for sets. For a random
permutation, the entries of `F_c` behave like independent variables with mean about `1/2`. A
block of size `(q - 1)²` reaches twice its mean with probability `exp(-Θ(N))`. There are only
`exp(O(√N log N))` choices of `c` and `U`, so a random permutation has no witness. Its large
eigenvalue (about `1.9q` at `n = 6`) comes from spread-out fluctuation instead.

So a proof of Conjecture 21 must join two mechanisms:
- (M1) near the tight case, a structural witness, such as a dense set of size `q - 1` or a
  fixed vector of `O`;
- (M2) far from the tight case, a bound from the fluctuation of `G_c`, which must hold with a
  margin.

The tight case is itself open beyond `n = 4`. Does each permutation with `Δ_A = 0` have a fixed
vector of `O`? Proposition 22 turns this into a question about designs. Is the design `E_c`
always that of `PG(n - 1, 2)`, with a labeling that matches a subspace of half dimension? If a
permutation with `Δ_A = 0` had no fixed vector, it would have `N·σ < √N + 2`. It would refute
the conjecture. A search for such permutations at `n = 6` is the cheapest decisive test.

## Results of [XPM] that Lean does not check

- `ρ ≥ 2/N` from the pairing of solutions, a factor 2 above Theorem 8.
- Quadratic permutations whose inverse is also quadratic have `ρ ≥ 1/√N`.
- `x²⁴¹` at 127 bits has `√N·ρ < 0.80927` and `√N·σ > 2.0302`.
- In odd dimension, the inverse map has `√N + 2 - O(N^{-1/2}) ≤ N·σ < √N + 2`. The proof uses
  Deligne's bound on hyper-Kloosterman sums.

## References

- [BLS26] T. Beyne, G. Leander, I. Schütt. *Pairwise independence of AES-like block ciphers.*
  EUROCRYPT 2026. ePrint 2025/1495.
- [LTV21] T. Liu, S. Tessaro, V. Vaikuntanathan. *The t-wise independence of
  substitution-permutation networks.* CRYPTO 2021. ePrint 2021/507.
- [LMM91] X. Lai, J. L. Massey, S. Murphy. *Markov ciphers and differential cryptanalysis.*
  EUROCRYPT 1991.
- G. Kyureghyan. *Crooked maps in F_{2^n}.* Finite Fields and Their Applications, 2007.
- L. Lamport. *How to write a proof.* American Mathematical Monthly, 1995.
- [XPM] The teammate repository `xor-permutation-mixing`, commit `4237b5d`. The cited notes are
  `research/pair-mixing/APN_PAIR_DESIGNS.md` (APN pair designs),
  `research/DIRECT_TV_LOWER_BOUNDS.md` (direct TV lower bounds),
  `research/benchmarks/SEVEN_BIT_APN_POWER_OPTIMA.md` (seven-bit census) and
  `research/pair-mixing/KASAMI_57_PAIR_REVERSALS.md` (Kasami reversals),
  `research/pair-mixing/INVERSE_PAIR_SPECTRUM.md` (inverse pair spectrum).
- J. F. Dillon, H. Dobbertin. *New cyclic difference sets with Singer parameters.* Finite Fields
  and Their Applications, 2004.
