# Spectral Uniformity and Pairwise Independence in XOR Key-Alternating Ciphers

This Lean 4 formalization accompanies the [paper](docs/main.pdf) by Anand John and Joonhyup Lee.
The table follows [Appendix A](docs/main.pdf#page=26). All declarations are in the `KeyAlternating` namespace.

| Result | Lean declarations |
| --- | --- |
| Pair reduction and upper bound | [`law_randomPerm_pair`](KeyAlternating/RandomPerm.lean#L51), [`tv_pair_eq`](KeyAlternating/Mixing.lean#L68), [`tv_sq_le_coll`](KeyAlternating/Mixing.lean#L107), [`contracts_excess`](KeyAlternating/Radius.lean#L153) |
| Sharp bound and equality | [`one_div_le_of_contracts`](KeyAlternating/Optimal.lean#L147), [`contracts_iff_star`](KeyAlternating/Optimal.lean#L316), [`gram_eq_of_star`](KeyAlternating/Optimal.lean#L195), [`star_iff_overlap`](KeyAlternating/Equality.lean#L45), [`star_iff_signed`](KeyAlternating/Equality.lean#L65), [`excess_eq_of_star`](KeyAlternating/Gap.lean#L554) |
| Attainment and strict containment | [`Crooked.star`](KeyAlternating/Crooked.lean#L286), [`Gold.crooked`](KeyAlternating/Gold.lean#L280), [`ExamplesFast.star_not_crooked`](KeyAlternating/ExamplesFast.lean#L91) |
| Parity and inversion | [`exists_delta_antidiag`](KeyAlternating/EvenDim.lean#L469), [`not_star_of_even`](KeyAlternating/EvenDim.lean#L411), [`Even.inv_starEven`](KeyAlternating/InverseUpper.lean#L313), [`StarEven.contracts`](KeyAlternating/StarEven.lean#L142), [`Even.frob_bound`](KeyAlternating/InversePair.lean#L172), [`Even.inv_optimal`](KeyAlternating/InverseUpper.lean#L351) |
| Long-run rate | [`worst_root_tendsto`](KeyAlternating/Radius.lean#L104), [`poweredNorm_root_tendsto`](KeyAlternating/NormRate.lean#L96), [`worst_ratio_root`](KeyAlternating/ErrorRatio.lean#L19), [`worst_ratio_tendsto`](KeyAlternating/ErrorRatio.lean#L28) |
| One-step minimizers | [`minimizer_iff_star`](KeyAlternating/Minimizers.lean#L131), [`rate_star`](KeyAlternating/PowerRate.lean#L151), [`Even.power_minimum`](KeyAlternating/Minimizers.lean#L173), [`Even.power_rate`](KeyAlternating/PowerRate.lean#L279), [`Even.inv_isPowerMinimizer`](KeyAlternating/Minimizers.lean#L163) |
| Two-word permutation | [`repeated`](KeyAlternating/Multiplier.lean#L45), [`repeated_factor`](KeyAlternating/Multiplier.lean#L73), [`Fast.DataAdjoint.formula`](KeyAlternating/DataAdjoint.lean#L21) |
| Bit exchange | [`Tag.evenOrder_apply`](KeyAlternating/BitExchange.lean#L46), [`Tag.oddOrder_bit_apply`](KeyAlternating/BitExchange.lean#L64) |
| State and step (6)–(7) | [`Difference.State.read`](KeyAlternating/DifferenceStep.lean#L29), [`Difference.step`](KeyAlternating/DifferenceStep.lean#L183), [`Difference.centered_step`](KeyAlternating/DifferenceStep.lean#L203), [`Difference.update_valid`](KeyAlternating/DifferenceStep.lean#L96) |
| Exchange (8) | [`Difference.exchange`](KeyAlternating/DifferenceExchange.lean#L99), [`Difference.even_step`](KeyAlternating/DifferenceBounds.lean#L183), [`Difference.odd_step`](KeyAlternating/DifferenceScalar.lean#L155) |
| Tag tests (9) | [`Difference.even_test`](KeyAlternating/TagTests.lean#L119), [`Difference.tests`](KeyAlternating/TagTests.lean#L126), [`Difference.no_return`](KeyAlternating/TagTests.lean#L78) |
| Scalar update (10)–(11) | [`Difference.expand`](KeyAlternating/DifferenceScalar.lean#L96), [`Difference.even_update`](KeyAlternating/DifferenceLeading.lean#L144), [`Difference.odd_projection`](KeyAlternating/DifferenceLeading.lean#L89), [`Difference.odd_entries`](KeyAlternating/DifferenceLeading.lean#L113), [`Difference.even_square`](KeyAlternating/DifferenceLeading.lean#L20), [`Difference.fifth`](KeyAlternating/DifferenceLeading.lean#L37) |
| Norm bounds (12)–(13) | [`Difference.slice_energy`](KeyAlternating/DifferenceExchange.lean#L46), [`Difference.tag_bound`](KeyAlternating/TagLift.lean#L89), [`Difference.even_lift`](KeyAlternating/DifferenceBounds.lean#L212), [`Difference.odd_lift`](KeyAlternating/DifferenceBounds.lean#L156) |
| Choice of the tag | [`Tag.choose_orbit`](KeyAlternating/TagOrbit.lean#L73), [`Tag.conjugate_changes`](KeyAlternating/TagTargets.lean#L91) |
| Choice of the extra bit | [`Tag.choose_rule`](KeyAlternating/OddBitRule.lean#L56), [`Tag.correct_profiles`](KeyAlternating/OddCorrection.lean#L46) |
| Character tests of (7) | [`Fast.test_step`](KeyAlternating/Channels.lean#L111), [`Fast.Channels.read_state`](KeyAlternating/Trajectory.lean#L105) |
| Finite powers (14) | [`Tag.even_orbit`](KeyAlternating/FastSwitchedEven.lean#L19), [`Tag.fast_switched_odd`](KeyAlternating/FastSwitchedOdd.lean#L29), [`Fast.eventually_both`](KeyAlternating/Widths.lean#L119) |
| Fast mixing (Theorem 5) | [`Fast.after_blocks`](KeyAlternating/SixBlocks.lean#L39), [`Fast.six_blocks`](KeyAlternating/SixBlocks.lean#L72), [`Fast.uniform_comparison`](KeyAlternating/RoundComparison.lean#L73) |
| Comparison for every pair | [`Fast.rounds_even`](KeyAlternating/RoundComparison.lean#L107), [`Fast.rounds_inverse`](KeyAlternating/RoundComparison.lean#L128) |

Lean proves the recurrence and estimates (6)–(13) directly on differences.
For (14), it applies (7) to characters and bounds the resulting Walsh coefficients.
Proposition 2 uses `native_decide`
and trusts the Lean compiler. Theorem 5 uses only Lean’s standard axioms.

Build the library with `lake build` and the paper with `make -C docs`.
