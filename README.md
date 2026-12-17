# Spectral Uniformity and Pairwise Independence in XOR Key-Alternating Ciphers

This Lean 4 formalization accompanies the [paper](docs/main.pdf) by Anand John and Joonhyup Lee.
The table follows [Appendix A](docs/main.pdf#page=24). All declarations are in the `KeyAlternating` namespace.

| Result | Lean declarations |
| --- | --- |
| Pair reduction and upper bound | [`law_randomPerm_pair`](KeyAlternating/RandomPerm.lean#L51), [`tv_pair_eq`](KeyAlternating/Mixing.lean#L68), [`tv_sq_le_coll`](KeyAlternating/Mixing.lean#L107), [`contracts_excess`](KeyAlternating/Radius.lean#L153) |
| Sharp bound and equality | [`one_div_le_of_contracts`](KeyAlternating/Optimal.lean#L147), [`contracts_iff_star`](KeyAlternating/Optimal.lean#L316), [`gram_eq_of_star`](KeyAlternating/Optimal.lean#L195), [`star_iff_overlap`](KeyAlternating/Equality.lean#L45), [`star_iff_signed`](KeyAlternating/Equality.lean#L65), [`excess_eq_of_star`](KeyAlternating/Gap.lean#L554) |
| Attainment and strict containment | [`Crooked.star`](KeyAlternating/Crooked.lean#L286), [`Gold.crooked`](KeyAlternating/Gold.lean#L280), [`ExamplesFast.star_not_crooked`](KeyAlternating/ExamplesFast.lean#L91) |
| Parity and inversion | [`exists_delta_antidiag`](KeyAlternating/EvenDim.lean#L469), [`not_star_of_even`](KeyAlternating/EvenDim.lean#L411), [`Even.inv_starEven`](KeyAlternating/InverseUpper.lean#L313), [`StarEven.contracts`](KeyAlternating/StarEven.lean#L142), [`Even.frob_bound`](KeyAlternating/InversePair.lean#L172), [`Even.inv_optimal`](KeyAlternating/InverseUpper.lean#L351) |
| Long-run rate | [`worst_root_tendsto`](KeyAlternating/Radius.lean#L104), [`poweredNorm_root_tendsto`](KeyAlternating/NormRate.lean#L96), [`worst_ratio_root`](KeyAlternating/ErrorRatio.lean#L19), [`worst_ratio_tendsto`](KeyAlternating/ErrorRatio.lean#L28) |
| One-step minimizers | [`minimizer_iff_star`](KeyAlternating/Minimizers.lean#L131), [`rate_star`](KeyAlternating/PowerRate.lean#L151), [`Even.power_minimum`](KeyAlternating/Minimizers.lean#L173), [`Even.power_rate`](KeyAlternating/PowerRate.lean#L279), [`Even.inv_isPowerMinimizer`](KeyAlternating/Minimizers.lean#L163) |
| Two-word permutation | [`repeated`](KeyAlternating/Multiplier.lean#L45), [`repeated_factor`](KeyAlternating/Multiplier.lean#L73), [`CompactSelection.CompactAdjoint.formula`](KeyAlternating/Compact/Selection.lean#L25) |
| Bit exchange | [`CompactMultiplier.evenOrder_apply`](KeyAlternating/Compact/Exchange.lean#L46), [`CompactOdd.oddOrder_bit_apply`](KeyAlternating/Compact/Exchange.lean#L64) |
| State and step (6)–(7) | [`Direct.State.read`](KeyAlternating/Direct/Step.lean#L29), [`Direct.step`](KeyAlternating/Direct/Step.lean#L183), [`Direct.centered_step`](KeyAlternating/Direct/Step.lean#L203), [`Direct.update_valid`](KeyAlternating/Direct/Step.lean#L96) |
| Exchange (8) | [`Direct.exchange`](KeyAlternating/Direct/Exchange.lean#L99), [`Direct.even_step`](KeyAlternating/Direct/Bounds.lean#L183), [`Direct.odd_step`](KeyAlternating/Direct/Scalar.lean#L155) |
| Tag tests (9) | [`Direct.even_test`](KeyAlternating/Direct/Tests.lean#L152), [`Direct.tests`](KeyAlternating/Direct/Tests.lean#L159), [`Direct.no_return`](KeyAlternating/Direct/Tests.lean#L111) |
| Scalar update (10)–(11) | [`Direct.expand`](KeyAlternating/Direct/Scalar.lean#L96), [`Direct.even_update`](KeyAlternating/Direct/Leading.lean#L144), [`Direct.odd_projection`](KeyAlternating/Direct/Leading.lean#L89), [`Direct.odd_entries`](KeyAlternating/Direct/Leading.lean#L113), [`Direct.even_square`](KeyAlternating/Direct/Leading.lean#L20), [`Direct.fifth`](KeyAlternating/Direct/Leading.lean#L37) |
| Norm bounds (12)–(13) | [`Direct.slice_energy`](KeyAlternating/Direct/Exchange.lean#L46), [`Direct.tag_bound`](KeyAlternating/Direct/Lift.lean#L89), [`Direct.even_lift`](KeyAlternating/Direct/Bounds.lean#L212), [`Direct.odd_lift`](KeyAlternating/Direct/Bounds.lean#L156) |
| Choice of the tag | [`CompactOdd.choose_orbit`](KeyAlternating/Compact/OddOrbit.lean#L73), [`CompactOdd.conjugate_changes`](KeyAlternating/Compact/Targets.lean#L91) |
| Choice of the extra bit | [`CompactOdd.choose_rule`](KeyAlternating/Compact/OddBitRule.lean#L56), [`CompactOdd.correct_profiles`](KeyAlternating/Compact/OddCorrection.lean#L46) |
| Finite powers (14) | [`CompactOdd.even_orbit`](KeyAlternating/Compact/FastSwitchedEven.lean#L19), [`CompactOdd.fast_switched_odd`](KeyAlternating/Compact/FastSwitchedOdd.lean#L29), [`CompactWidths.eventually_both`](KeyAlternating/Compact/Widths.lean#L125) |
| Fast mixing (Theorem 5) | [`Fast.after_blocks`](KeyAlternating/SixBlocks.lean#L39), [`Fast.six_blocks`](KeyAlternating/SixBlocks.lean#L72), [`Fast.uniform_comparison`](KeyAlternating/RoundComparison.lean#L75) |
| Comparison for every pair | [`Fast.rounds_even`](KeyAlternating/RoundComparison.lean#L109), [`Fast.rounds_inverse`](KeyAlternating/RoundComparison.lean#L130) |

Lean proves the recurrence and estimates (6)–(13) directly on differences.
For the finite-power bound (14), Lean proves contraction in Walsh coordinates
for the same permutation. Proposition 2 uses `native_decide`
and trusts the Lean compiler. Theorem 5 uses only Lean’s standard axioms.

Build the library with `lake build` and the paper with `make -C docs`.
