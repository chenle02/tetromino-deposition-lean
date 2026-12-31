# A1 Airy and flat TASEP port

The source is Le Chen's [airy1-gumbel-lean](https://github.com/chenle02/airy1-gumbel-lean/tree/3ede111e78e8b55f663a308de0329c5fede96eae/contrib/Airy1GumbelContrib)
at `3ede111e78e8b55f663a308de0329c5fede96eae`, under
`contrib/Airy1GumbelContrib`. The companion paper is Le Chen and Fei Pu,
*Gumbel fluctuations of the maximum of the Airy₁ process*, arXiv 2611.23658.
See [LICENSE](LICENSE), [NOTICE.md](NOTICE.md) and [CITATION.cff](CITATION.cff)
from that revision. The original file headers and mathematical references
are retained. In particular `FredholmDet/Hadamard.lean` credits
`rmt-foundations-lean` at `af3b6edb57330747982dba2e2565d102a56613cb`.

The source used Lean 4.35.0 and Mathlib `cfc55fc5`. This import uses Lean
4.37.1 and the existing Mathlib `58f6e1ab`. Files use the project module
prefix `TetrominoDeposition.Goe.Airy1GumbelContrib`, public imports
and an exposed public section. Declaration namespaces stay as in the
source. Line numbers below refer to the source revision.

## Shared analysis modules

| Module | Retained declarations and dependencies |
|---|---|
| `Airy/Airy` | The definition of `Complex.airyAi` at 51–60 is shared via `../FlatAiryDefs.lean`. All other declarations are retained. |
| `Airy/AiryODE` | All declarations. |
| `Airy/AiryReal` | The definition of `airyAiReal` at 95–97 is shared via `../FlatAiryDefs.lean`. All other declarations are retained. |
| `Airy/AiryBessel` | The three results on values at the origin at 851–915. No Bessel function implementation is needed here. |
| `FredholmDet/Hadamard` | All declarations. |
| `FddMeasure/FredholmSeries` | Through the row-bound limit at 257. The two definitions at 22–32 are shared via `../FlatAiryDefs.lean`. The `Adjoint` import supplies the `InnerProduct` scope after the trace class imports are dropped. |

All six modules retain their declarations verbatim. The normal build reports
three deprecation warnings (`Polynomial.ext` once and `Real.exp_nat_mul`
twice) and two tactic-style warnings for a single use of `<;>`.

## Import used by A1

[AiryFdd.tendsto_flatTasepCdf_extendedSeries](FddMeasure/TasepScaling.lean#L545)
is the source theorem at `FddMeasure/TasepScaling.lean` 536–538. The limit
is the Fredholm series itself. This avoids the subsequent conversion to a
determinant on a Hilbert space. 
At the original pin the transitive import graph under `TasepScaling` contains
71 local files (62,642 lines). To identify which declarations it uses,
start at the series theorem in the original Lean environment, visit the
constants in each type and body recursively, and stop outside the two Airy
libraries. This reaches 1,260 local constants, including generated constants,
in 17 source files. We retained whole sections for readability. The port
uses 16 modules here (10,685 lines) plus 235 lines in the three shared
files next to this directory. The heat kernel accounts for the difference
in file count. Neither a package requirement nor a Mathlib update is needed.

| Source module | Changes to layout and imports |
|---|---|
| `Airy/AiryContour` | All declarations. |
| `AiryKernel/BackwardAiry` | Only `heatKernel`, lines 74–77, via `../FlatAiryDefs.lean`. |
| `FddMeasure/BoxCdf` | `orthant` (21–23) is in `../FlatTasepCdfDefs.lean`. Keep `measurableSet_orthant` (106–108). |
| `FddMeasure/FlatTasep` | Lines 15–83 are in `../FlatTasepDefs.lean`. Lines 450–472 are in `../FlatTasepCdfDefs.lean`. Omit only the unrelated rectangle lemma at 528–535. |
| `FddMeasure/AiryExtendedPath` | Five definitions (31–57) are in `../FlatAiryDefs.lean`. Keep the three estimates at 59–73, 124–139 and 763–769. Import the product integral directly. |
| `FddMeasure/TasepTransition`, `TasepSignedArray`, `TasepKernel` | All declarations. |
| `FddMeasure/TasepSaddle` | All declarations. Import `Mathlib.Analysis.Calculus.Deriv.Polynomial` and `Mathlib.Topology.Algebra.Polynomial` directly for `bfpCircle_integral_coeff` (256). The smaller import graph no longer brings in both results. |
| `FddMeasure/TasepBinomial`, `TasepScaling` | All declarations. `TasepBinomial` gets `heatKernel` from `FlatAiryDefs`. |

## Declaration changes

A text comparison against the pinned sources matched 645 declarations in
the 16 modules and three shared files. This counts top-level definitions,
abbreviations, instances, lemmas and theorems, before any Lean-generated
declarations. All 645 have their original names and statements. All
definition bodies and 641 complete declarations match the source text,
counting an export attribute separately. Four proofs changed. The
heartbeat limit stays at the Lean default.

As in the source, 25 of these 645 declarations are public at the root or
in `Real`, including `heatKernel`, `airyAiReal` and
`Real.Gamma_four_thirds`. If a future Mathlib import introduces the same
fully qualified name, Lean reports a duplicate declaration.

| Source and line | Declaration | Adaptation for Lean 4.37.1 |
|---|---|---|
| `Airy/AiryContour` 141 | `AiryContour.norm_Ek_le` (private) | Drop the last `ring_nf` equality in the calculation. The preceding bound already has the required right side after unfolding `gdom`. The redundant normalization timed out. |
| `FddMeasure/TasepSignedArray` 232 | `AiryFdd.tasepDet_piecewise_diagonal` | Use `M.toBlock p p` on the left of the local facts `hAA` and `hDD` to match `twoBlockTriangular_det`. The public conclusion still uses `toSquareBlockProp`. |
| `FddMeasure/TasepSignedArray` 260 | `AiryFdd.tasepDet_add_diagonal` | The local multilinear map takes `RingHom.id ℝ` as its first explicit argument. |
| `FddMeasure/TasepKernel` 1374 | `AiryFdd.tasepDual_annihilate` (private) | The induction case in `Nat.strong_induction_on` is named `ind` in this Mathlib release. |

The one export exception is `AiryFdd.tasepPrincipalArray`
(`FddMeasure/TasepSignedArray` 1708). Its definition uses the private
helper `tasepOrderedLayer`. Adding `@[no_expose]` keeps the helper private
under the module system. The declaration remains public, with the same
type and body. Its body is used only inside that module.

## Warnings and audit

The normal build reports 151 warnings on retained upstream code, including
the five reported above for the shared analysis modules. No linter is
disabled. 

| Warning group | Count |
|---|---:|
| Deprecated names | 55 |
| Unused tactic | 33 |
| Unused simplifier argument | 27 |
| Tactic sequencing | 16 |
| Unnecessary `simpa` | 9 |
| Unreachable tactic | 7 |
| Unused local name | 2 |
| Prefer `let` to `letI` | 2 |

Of the 55 deprecations, 30 concern `Matrix.toSquareBlockProp`, 10 concern
measure operations, 10 concern exponentials, three concern `if_pos` or
`if_neg`, one concerns `Polynomial.ext` and one concerns `Set.mem_setOf_eq`.
