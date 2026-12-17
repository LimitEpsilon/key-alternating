import KeyAlternating.Compact.Exchange
import KeyAlternating.Compact.FastEven
import KeyAlternating.Compact.FiniteRounds
import KeyAlternating.Compact.LocalEvaluation

/-!
# Fast pair mixing with a linear number of stored bits

The tag and bit are evaluated by local tests in a fixed order on field words.
The data map is the trace adjoint of a linearized polynomial with three coefficients.
The elementary construction uses a cutoff for the tag and, in odd widths, eight
for the bit. The alternative with unchanged inversion uses one Kloosterman value.
-/
