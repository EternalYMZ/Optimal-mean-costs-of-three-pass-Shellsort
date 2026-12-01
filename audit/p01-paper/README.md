# Lean proofs for the P01 paper

The library models ordinary insertion on a uniform permutation of distinct ranks. Each pass reads the actual output of the preceding pass. The two cost counters include successful right shifts and key comparisons with stopping comparisons. The optimum for each counter ranges over legal gaps selected before the permutation is drawn.

Install the toolchain in `lean-toolchain`, then run the following in the project root. The first run needs the mathlib revision recorded in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean audit/p01-paper/VerifyPaper.lean
lake env lean audit/p01-paper/VerifyEstimates.lean
```

The 22 named statements in the paper and its appendices are listed by LaTeX label with their Lean declarations. [Statement-by-statement index](paper-statements.md)

The verification file enumerates the theorem roots. With `leanexport` 3.1.0 and the Lean 4.36.0 `leanchecker` executable on the toolchain path, the following command exports their union and checks it in an empty Lean environment. The Python script requires Python 3.11 or later.

```sh
python audit/p01-paper/check.py --fresh --receipt paper-replay.json
python audit/p01-paper/check.py --group estimates --fresh --receipt estimates-replay.json
```

| Paper result | Lean entry |
| --- | --- |
| Janson–Knuth absolute error for every length and every ordered positive coprime pair | [Finite and uniform error bounds](../../P01Proofs/FirstConjecture.lean) |
| All-size one-sided additive bound and its halving when the first gap is one modulo the second | [Executed final shifts](../../P01Details/OneSided.lean) |
| Necessary and sufficient conditions for optimal order, for both counters | [All-gap order classification](../../Shellsort/F09OrderFinite.lean) |
| Three-pass global coefficient, its enclosure, the entire optimizing set, and eventual coprimality | [Variational and optimal-family statements](../../Shellsort/F09Verified.lean) · [Strict coefficient enclosure](../../Shellsort/F09CertificateKnots.lean) |
| Actual costs in a compact positive critical rectangle at every fixed gcd | [Uniform additive error](../../P01Proofs/CompactCost.lean) · [Integer-clock last pass](../../P01Proofs/PaperLast.lean) |
| Signed error at coprime critical scales | [Uniform expansion, positivity and both orders of magnitude](../../P01Proofs/SignedRectangle.lean) |
| Additive error for unrestricted and noncoprime optima | [Both minimized costs](../../P01Proofs/VerifiedMinimum.lean) · [One table for adjacent lengths](../../P01Proofs/SharedTrial.lean) |
| Best noncoprime coefficient and divisor | [Attainment](../../P01Proofs/DivisorTwoAttainment.lean) · [Sharp upper and lower endpoints](../../P01Proofs/DivisorTwoTrial.lean) · [Eventual divisor two](../../Shellsort/F09DivisorTwo.lean) |
| Fixed-shape balance and scale penalty | [Exact variational identity](../../Shellsort/F09ScalePenalty.lean) |
| Four-pass optimum for fixed and variable divisors | [Physical cost decomposition](../../P01Proofs/UniformLift.lean) · [Fixed-divisor additive remainder](../../P01Proofs/FourthMinimum.lean) · [Eventual divisor two](../../P01Proofs/GlobalLift.lean) · [Necessary and sufficient family condition at the real scale n/2](../../P01Proofs/PaperFamily.lean) |
| Historical three-pass and explicit four-pass tables | [Executable gap rules and cost limits](../../P01Proofs/HistoricalTable.lean) · [Three-pass interval](../../P01Proofs/HistoricalCoefficient.lean) · [Four-pass upper bound](../../P01Proofs/HistoricalBounds.lean) |
| Deterministic cost and displacement for one pass | [All inequalities on the same input](../../P01Proofs/PassInterface.lean) |
| First-pass identities and sharp bounds on mean footrule | [Finite boundary correction](../../Shellsort/FirstPassCostBounds.lean) · [Upper constant π/8](../../P01Proofs/FootruleUpper.lean) · [Lower constant for every length](../../P01Proofs/FirstFluctuation.lean) |
| Two-pass displacement and finite second-pass window | [Physical displacement](../../Shellsort/TaggedUpper.lean) · [Second-pass interval](../../Shellsort/F09SecondLimit.lean) |
| Circle variance, physical arc lower bound and separate finite optima | [Both trace bounds](../../P01Proofs/ArcTraceSharp.lean) · [Executed last-pass lower bound](../../P01Proofs/LastFluctuation.lean) · [Finite 1/64 lower bounds](../../P01Proofs/FiniteOptimum.lean) · [Two upper witnesses](../../Shellsort/ThreePassRefinedUpper.lean) |
| Additive and entropy lower bounds and coprime scale bounds | [Exact additive coefficient](../../P01Proofs/AppendixAdditive.lean) · [Entropy and footrule](../../P01Proofs/PaperEntropy.lean) · [Coprime inequalities](../../P01Proofs/AppendixScales.lean) |
| Second-pass rounding at all sizes and the noncritical asymptotic coefficient | [Sharp finite error](../../P01Details/SecondPaperFinite.lean) · [Limit](../../P01Details/SecondNoncritical.lean) |
| Explicit divisor budget and logarithmic scale deviation | [Both cost budgets](../../P01Details/PaperDivisorBudget.lean) · [Scale deviation](../../P01Details/PaperScaleLog.lean) |
| Five shape intervals, strict separation above 0.646, and the explicit near-optimal trial | [Ten rational bounds, strict floor and witness at 291/200](../../P01Details/LargerDivisorStrict.lean) |
| All 26 printed endpoints at the 13 quadrature nodes | [Exact statement of the table](../../P01Details/PaperTableIntervals.lean) |
| Exact phase identities and normal approximation | [Both paper identities with signed nearest integer and fractional part](../../P01Proofs/PaperPhaseVariance.lean) · [Arc variance](../../Shellsort/F09PhaseArc.lean) · [Visit variance](../../Shellsort/F09PhaseVisits.lean) · [Finite Stein estimate](../../P01Proofs/AbsoluteMoment.lean) |
| Parity sign, unique equality case, uniform deficit order, and the 20-key example | [Every $n\ge1$ and odd $h\ge3$, with equality exactly at $(n,h)=(2,3)$](../../P01Proofs/ParityOrder.lean) · [Exact rational example](../../P01Proofs/ParityExample.lean) |

The global finite sign conjecture for two arbitrary ordered coprime gaps is a separate extension. The signed theorem in this paper concerns compact critical windows and the all-size parity case. [Theorem signature index](VerifyPaper.lean)


## Recheck the numerical table

The two paper exports have distinct roots. The first covers the named results. The second covers the additional estimates in the text. Their proof closures share many declarations. [Paper receipt](kernel.json) · [Additional estimates receipt](estimates-kernel.json)

The main enclosure uses twelve lower endpoints and the upper trial. The historical table also uses the upper endpoint at one. The remaining twelve endpoints use 1,537 integer rows. The row generator reproduces all 206 native table source files byte for byte. [Generation record](table/regenerated.json) Each of the twelve has a separate export from the native Lake library. The final check assembles the thirteen two-sided intervals. [Twelve endpoint receipts](table/receipts) · [Independent integer scores](table/integer-scores.json)

After `lake build`, run the commands below from the repository root. Use a fresh output directory to replay all twelve exports.

```sh
python audit/p01-paper/table/check_integer_rows.py --project . --output integer-results.json
python audit/p01-paper/table/native_replay.py --project . --output table-replay --jobs 1
python audit/p01-paper/table/finish.py --project . --receipts table-replay
```

To regenerate the first node and the aggregate statement in a temporary directory and compare the result byte for byte, run `python audit/p01-paper/table/generate_native.py --node 1/2 --table`.
