# Tetromino deposition in Lean

Lean 4 proofs of the main results of the book *Tetromino deposition, height fluctuations and KPZ scaling* by Le Chen.

Version 1.0.0.

The book and its source are in the repository [tetromino-deposition](https://github.com/chenle02/tetromino-deposition). The SHA-256 given for the book in `coverage.yaml` is that of `paper/main.pdf`.

Unit cells fall on the columns of a surface that starts flat. Each site of the integer line has an independent Poisson clock of rate one, and each time the clock rings one cell falls there. With probability α the cell sticks as soon as its side touches a higher neighbouring column. Otherwise it lands on top of its own column. At α = 0 the columns are independent. At α = 1 this is nearest-neighbour ballistic deposition.

The variance of the height at one column at time t lies between constant multiples of t(1+αt)^(-1/3), with the same constants for all t ≥ 0 and all 0 ≤ α ≤ 1. So it has order t while αt is bounded, and order α^(-1/3) t^(2/3) once αt is large.

For each fixed α > 0 the variance divided by t^(2/3) has a positive limit. The height, centred and divided by t^(1/3), converges in law to a positive multiple of the GOE Tracy–Widom variable.

On a ring of L columns there is a second time scale. For fixed α > 0 and large L, the variance has order t^(2/3) from a time that depends on α up to L^(3/2), and order t/√L after that. The expected squared width then stays of order L.

A tetromino consists of four unit cells connected by shared edges. A supported piece comes to rest when the floor or a cell below holds it. An edge-first piece also comes to rest when its side touches a neighbouring cell. For the supported square alone, and for the upright bar of four cells alone with edge-first contact, the variance on the line has order t^(2/3) for large t. For every mixture of tetrominoes and single cells on the line, the variance has an upper bound of order t and a lower bound of order √t up to logarithms. The constant in the lower bound depends on the mixture.

The case α = 1 is also treated in the works credited [below](#credits).

Lean has checked these statements from the definition of the model, with no unproved hypothesis. In the book and in the code a cell that sticks has contact E, for edge, and any other cell has contact S, for support.

Questions, corrections and missed references are welcome. For anything about the mathematics or the book, please use the [issue page of the book's repository](https://github.com/chenle02/tetromino-deposition/issues). For the Lean code, please use the [issue page of this repository](https://github.com/chenle02/tetromino-deposition-lean/issues). You can also write to Le Chen at <le.chen@auburn.edu>. There is a Zulip channel for discussion of the book. Write to the same address for an invitation.

## What is proved

25 results of Chapter 1 of the book. The third column is a summary in words. **The Lean statement is what is proved**: follow the link in the last column.

| No. | Label | In words | Lean theorem | Lean statement |
|---|---|---|---|---|
| 1.1 | `T:tt-order` | Line, flat start, sticky fraction 0 < α ≤ 1 fixed: for all large t the variance of the height at a site lies between two positive multiples of t^(2/3). | [`Endgame.lineOrder`](TetrominoDeposition/Endgame/LineOrderClosure.lean#L21) | [`LineOrder`](TetrominoDeposition/Endgame/LineOrderTarget.lean#L21) |
| 1.2 | `T:rc-powers` | Ring of L columns, flat start, either clock, 0 < α ≤ 1 fixed, L large: the speed differs from the speed on the line by order 1/L, and the expected squared width and the two variances change their growth at time of order L^(3/2). Table of orders before and after. | [`Ring.rcPowers`](TetrominoDeposition/Ring/RcPowersClosure.lean#L124) | [`RcPowers`](TetrominoDeposition/Ring/RcPowersTarget.lean#L17) |
| 1.3 | `T:goe-flat` | Line, flat start, 0 < α ≤ 1 fixed: the height at a site, minus vt and divided by σ t^(1/3), converges in law to 4^(-1/3) times a GOE Tracy–Widom variable. Here v is the speed, and σ > 0 is a constant fixed by α. | [`Goe.flatLaw`](TetrominoDeposition/Goe/UniverseClosure.lean#L37) | [`FlatLawTarget`](TetrominoDeposition/Goe/FlatTarget.lean#L34) |
| 1.4 | `C:goe-variance` | In the setting of T:goe-flat: the variance divided by t^(2/3) converges to σ² 4^(-2/3) times the variance of the GOE Tracy–Widom law. One law serves T:goe-flat and C:goe-variance. | [`Goe.flatLawAndVariance`](TetrominoDeposition/Goe/UniverseClosure.lean#L33) | [`FlatLawAndVarianceTarget`](TetrominoDeposition/Goe/UniverseTarget.lean#L39) |
| 1.5 | `T:mix-order` | Bounds with constants that do not depend on α in [0,1]: the variance at all t ≥ 0, between multiples of t(1+αt)^(-1/3), the same on the sticky clock, the change of speed with the slope, the lag of the mean, the mean absolute deviation, the tails, the L^q norms (constants depend on q). | [`Mix.mixOrder`](TetrominoDeposition/Mix/MixOrder.lean#L37) | [`MixOrderTarget`](TetrominoDeposition/Mix/OrderTarget.lean#L177) |
| 1.6 | `T:exit-up` | Fix 0 < ε ≤ 1/4000. For all small enough α > 0, depending on ε, the ratio of the variance to t first leaves the band 1 ± ε through the top, at a time of order 1/α. | [`Later.Crossover.exitUp`](TetrominoDeposition/Later/ExitUp/Closure.lean#L21) | [`ExitUp`](TetrominoDeposition/Later/ExitUp/Target.lean#L50) |
| 1.7 | `T:no-spatial-limit` | Let α → 0 and T → ∞. If αT stays bounded, the heights divided by √T have no continuous limit in space, for any common centring and any mesh that tends to 0. If αT → 0, the centred heights divided by √T, at a fixed number of sites, converge in law to independent normal variables. | [`Mix.noSpatialLimit`](TetrominoDeposition/Mix/NoSpatialLimitProof.lean#L17) | [`NoSpatialLimit`](TetrominoDeposition/Mix/NoSpatialLimitTarget.lean#L43) |
| 1.8 | `T:single-variance` | There is an absolute γ > 0 such that, up to absolute constant factors, the variance is at least t/√(1+αt) and at most t/(1+αt)^(2γ), for all t ≥ 0 and 0 ≤ α ≤ 1. | [`Mix.singleVariance`](TetrominoDeposition/Mix/SingleVarianceProof.lean#L31) | [`SingleVariance`](TetrominoDeposition/Statement.lean#L96) |
| 1.9 | `T:fixed-comparison` | 0 < α ≤ 1 fixed, t large: the variance is comparable to the square of a scale b(t) that is defined by the speed as a function of the slope. | [`Cell.fixedComparison`](TetrominoDeposition/Cell/FixedComparison/Closure.lean#L29) | [`FixedComparison`](TetrominoDeposition/Cell/FixedComparisonTarget.lean#L27) |
| 1.10 | `T:power-velocity` | Uniformly in α in [0,1]: except for velocities in a set of length at most C A^(-η), the variance on the sticky clock exceeds A^(2/3-η) at every age s ≥ A. At almost every velocity in the band the lower growth exponent is at least 2/3. | [`Mix.powerVelocity`](TetrominoDeposition/Mix/PowerVelocityProof.lean#L19) | [`PowerVelocityTarget`](TetrominoDeposition/Mix/PowerVelocityTarget.lean#L49) |
| 1.11 | `P:ring-variance` | On a ring the variance at one column is the mean squared width plus the variance of the spatial mean. | [`Ring.ringVariance`](TetrominoDeposition/Ring/VarianceProof.lean#L148) | [`RingVarianceTarget`](TetrominoDeposition/Ring/VarianceTarget.lean#L68) |
| 1.12 | `T:independence` | On a ring with independent clocks the column heights are independent exactly when no piece touches or sticks to a neighbouring column. With a fixed number of launches they are never independent. | [`Later.Basic.ringIndependence`](TetrominoDeposition/Later/Basic/RingIndependence.lean#L17) | [`RingIndependence`](TetrominoDeposition/Later/Basic/Target.lean#L45) |
| 1.13 | `T:width-classification` | On a ring the mean squared width stays bounded exactly when some piece has width at least two or sticks. Otherwise there are exact formulas. | [`FiniteRing.anchorWidth`](TetrominoDeposition/FiniteRing/AnchorWidthClosure.lean#L22) | [`AnchorWidth`](TetrominoDeposition/FiniteRing/AnchorWidthTarget.lean#L22) |
| 1.14 | `T:rate-classification` | On a ring, for a jar whose columns interact: the variance rate per launch at fixed count is zero exactly for jars of squares at L = 3 and of horizontal bars at L = 5, 6, 7. For every other such jar there is an explicit positive lower bound. | [`FiniteRing.rateClassification`](TetrominoDeposition/FiniteRing/RateClassificationClosure.lean#L20) | [`RateClassification`](TetrominoDeposition/FiniteRing/RateClassificationTarget.lean#L27) |
| 1.15 | `T:width-limit` | Flat start, any jar, a fixed time t. As L → ∞ through odd ring sizes, the squared width converges in L¹ to the variance of the height on the line at time t. This holds for Poisson clocks and for a fixed number of launches j with j/L → t. | [`FiniteRing.widthLimit`](TetrominoDeposition/FiniteRing/WidthLimit/Closure.lean#L20) | [`WidthLimit`](TetrominoDeposition/FiniteRing/WidthLimitTarget.lean#L29) |
| 1.16 | `T:line-variance` | Line, flat start, any mixture of the 19 tetromino orientations and the single cell, any t ≥ 0: explicit lower bound log(1+t)/146, upper bound 240000 t, and a lower bound of order √t up to logarithms, whose constant depends on the smallest positive probability in the jar. | [`LineVariance.heightVarianceOnLine`](TetrominoDeposition/LineVariance/Closure.lean#L36) | [`HeightVarianceOnLine`](TetrominoDeposition/LineVariance/LineVarianceTarget.lean#L51) |
| 1.18 | `T:ring-sign` | The speed on a ring is strictly increasing in the size of the ring and strictly below the speed on the line, unless the columns do not interact. | [`Ring.ringSign`](TetrominoDeposition/Ring/Sign/Closure.lean#L19) | [`RingSignTarget`](TetrominoDeposition/Ring/SignTarget.lean#L53) |
| 1.19 | `T:sh-order` | For large t, the t^(2/3) order of the variance also for the supported square and for the upright bar with edge-first contact. | [`TwoPieces.shOrder`](TetrominoDeposition/TwoPieces/ShOrder.lean#L42) | [`ShOrder`](TetrominoDeposition/TwoPieces/ShOrderTarget.lean#L64) |
| 1.20 | `T:power-upper` | Upper bounds uniform in α: a strict bound for the change of speed between slopes 0 and 1, a power saving for the fourth moment, and an upper bound for the variance. | [`Mix.powerUpperAll`](TetrominoDeposition/Mix/PowerUpperProof.lean#L126) | [`PowerUpperTarget`](TetrominoDeposition/Mix/PowerUpperTarget.lean#L40) |
| 1.21 | `T:uniform-lower` | Lower bounds uniform in α: for the variance at all ages, and at large ages for the first absolute moment and, in a limited range of distances, for spatial differences. | [`Mix.uniformLower`](TetrominoDeposition/Mix/UniformLower/Closure.lean#L54) | [`UniformLower`](TetrominoDeposition/Mix/UniformLowerTarget.lean#L67) |
| 1.22 | `T:fixed-gain` | 0 < α ≤ 1 fixed: for all large t the mean absolute deviation is at least of order t^(1/4). | [`FixedLine.fixedGain`](TetrominoDeposition/FixedLine/FixedGain.lean#L67) | [`FixedGainTarget`](TetrominoDeposition/FixedLine/FixedGainTarget.lean#L24) |
| 1.23 | `T:position` | 0 < α ≤ 1 fixed: for all large t the variance is at least of order t^(1/2+η) for some η > 0. | [`FixedLine.positionPower`](TetrominoDeposition/FixedLine/Position.lean#L33) | [`PositionTarget`](TetrominoDeposition/FixedLine/PositionTarget.lean#L24) |
| 1.24 | `T:fixed-space` | 0 < α ≤ 1 fixed: bounds for spatial differences of the height, uniform in the distance and in time. | [`Cell.fixedSpace`](TetrominoDeposition/Cell/FixedSpaceClosure.lean#L214) | [`FixedSpace`](TetrominoDeposition/Cell/FixedSpaceTarget.lean#L27) |
| 1.25 | `T:fixed-scale` | 0 < α ≤ 1 fixed, t large: the variance and all moments of spatial differences in terms of the scale b(t), and the growth exponents in terms of the speed. | [`Cell.fixedScale`](TetrominoDeposition/Cell/FixedScale/Closure.lean#L31) | [`FixedScale`](TetrominoDeposition/Cell/FixedScaleTarget.lean#L28) |
| 1.26 | `T:rc-scales` | Ring, flat start, 0 < α ≤ 1 fixed, L large: the orders of the expected squared width and the two variances, and of the variance rates, in terms of the scales on the line. | [`Ring.rcScales`](TetrominoDeposition/Ring/RcScalesAll.lean#L14) | [`RcScales`](TetrominoDeposition/Ring/RcScalesTarget.lean#L22) |

In T:mix-order the sticky clock with α = 0 is a Brownian model.

Some statements say "for all constants with these properties" or "for every height process on the line". They would say nothing if no such object existed. Three more theorems prove that the objects exist, and that two of the constants are unique.

- For 1.3 and 1.4: the statements speak of the speed v and the constants D and Λ through the properties that define them. [`Goe.flatParametersAt`](TetrominoDeposition/Goe/UniverseClosure.lean) proves that these constants exist for every α in (0,1], in every universe. [`Goe.lineConstants`](TetrominoDeposition/Goe/ConstantsClosure.lean) proves in universe 0 that D and Λ are unique.
- For 1.18, where the jar is arbitrary: [`Graphical.graphicalConstruction`](TetrominoDeposition/Graphical/Construction.lean) proves that the height process exists for every jar and every initial profile, for almost every realization of the clocks.

The Lean names in the tables are shortened. Each of them begins with `TetrominoDeposition.`. In the Lean code the scale b(t) of the book is called `B t`. The comments write b(t), or keep the letter `B` of the code. The number 1.17 in the book is a remark and has no Lean theorem. Labels such as `T:tt-order` are the names of the results inside the book. The comments in the code use them because they do not change when results are renumbered. A chapter number in a comment is that of version 1.0.0 of the book. For a theorem of Chapter 1 a comment names Chapter 1, where it is stated, or the chapter that contains its proof; a few comments name a chapter for the notation.

Five results of later chapters are proved as well. They are not among the 25 results above, and the comparator described under [Credits](#credits) does not cover them:

| No. | Label | In words | Lean theorem | Lean statement |
|---|---|---|---|---|
| 2.2.1 | `L:one-map` | One launch keeps the order of two profiles, commutes with adding a constant and does not increase their distance. It is the landing rule of the model. | [`Later.Basic.oneMap`](TetrominoDeposition/Later/Basic/OneMap.lean#L18) | [`OneMap`](TetrominoDeposition/Later/Basic/Target.lean#L22) |
| 2.4.1 | `L:attractive` | With the same launches a higher start gives a higher surface. Adding a constant to the start adds it to the result. The largest difference between two surfaces never grows. | [`Later.Basic.attractive`](TetrominoDeposition/Later/Basic/Attractive.lean#L18) | [`Attractive`](TetrominoDeposition/Later/Basic/Target.lean#L34) |
| 5.1.1 | `L:transpose` | Ring, empty start: the height at a site has the same law as the maximum of a second process that reads the launches in the opposite direction. For a fixed number of launches and for a fixed time. | [`Later.Transpose.oneTimeDuality`](TetrominoDeposition/Later/Transpose/Proof.lean#L275) | [`OneTimeDuality`](TetrominoDeposition/Later/Transpose/Target.lean#L52) |
| 6.2.1 | `L:count-depth` | After m launches at uniform sites on a ring: a tail bound and an exponential moment for the length D of the longest chain of launches that the height at a site depends on. The height from a flat start is at most 4D. | [`Later.countDependence`](TetrominoDeposition/Later/CountDepth/Proof.lean#L24) | [`CountDependence`](TetrominoDeposition/Later/CountDepth/Target.lean#L22) |
| 6.2.2 | `L:insertion-size` | One extra launch at a given site changes the heights by at most 4 min(L, 1 + log 6 + 24em/L) on average. | [`Later.insertionSize`](TetrominoDeposition/Later/Insertion/Proof.lean#L104) | [`InsertionSize`](TetrominoDeposition/Later/Insertion/Target.lean#L22) |

Many other lemmas of the book are proved on the way. This list names only the results that were compared with the book one by one.

## What is not proved

- The other results of the book. This repository covers the results in the tables above and what their proofs need. It does not cover the paragraph "Two mixtures" after Theorem 1.19, whose proof is not in the book.
- That the summaries above, or the text of the book, say the same as the Lean statements. Lean checks proofs. Whether a definition describes the right model is a question for a reader. See "How to read a statement".
- Values of constants, except those written in a statement. "Of order t^(2/3)" means that constants exist.
- The limit law for tetrominoes or for mixtures, a limit for several sites or times together, and any statement about a rate of convergence. The two GOE results concern one site, a flat start and the single cell with a fixed α > 0.
- The simulations in the book.

Four propositions of the book are proved there on paper. Their Lean proofs are in progress and are not part of this version. All four concern the single cell with a fixed 0 < α ≤ 1.

| No. | Label | In words | Status |
|---|---|---|---|
| 17.9.1 | `P:rc-speed-limit` | Take the limit in time first. As L → ∞, L times the difference between the ring speed at tilt p/√L and the untilted line speed tends to Λ(p² − D)/2, locally uniformly in p. | proved on paper; Lean proof in progress |
| 17.10.1 | `P:rc-bridge` | Remove the tilt p/√L and pin the stationary profile at zero. Let W be its width. As L → ∞ with p bounded, the profile divided by √L converges in law to a Brownian bridge of variance rate D, and W²/L converges in law with all fixed positive moments. | proved on paper; Lean proof in progress |
| 18.26.1 | `P:goe-small-slopes` | The speed on the line has curvature Λ at zero slope. As t and L grow, b(t)³/t tends to Λ/2 and T(L)/L^(3/2) tends to 2/Λ. | proved on paper; Lean proof in progress |
| 18.27.1 | `P:goe-profile-law` | For any single admissible initial profile and any one dyadic time in (0, 1], each subsequential limit of the rescaled rewards gives the same law of the whole output profile as the reference model. | proved on paper; Lean proof in progress |

In these rows D and Λ are the constants of 1.3 and 1.4: on the line the variance of the sum of l consecutive stationary slopes grows as Dl, and Λ measures the response to a small tilt. The scale b(t) is that of 1.9. T(L) is the time that a surface of slope 1/√L needs to gain the height √L over a flat one, at their limiting speeds on the line. An initial profile f is admissible if it is continuous with f(x)/x² → 0 as |x| → ∞, or finite on a nonempty finite set of points and −∞ elsewhere.

## Axioms

Every result uses at most the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`. The library has no `sorry`, no axiom of our own and no `native_decide`. Only the comparator file `Challenge.lean` contains `sorry`. Its 25 are intended and stand in place of the proofs, see `scripts/comparator/README.md`. The file [Audit.lean](Audit.lean) makes Lean print the axioms of the 30 results in the tables and of the three further theorems named above.

The 25 results of Chapter 1 are stated for sample spaces of every size that Lean allows (in every universe).

## How to build and check

You need `git`, `curl` and [elan](https://github.com/leanprover/elan), the version manager of Lean. On Linux and macOS this command installs elan. Its page has the command for Windows.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

The installer asks one question; press Enter to accept the default. Then run `source $HOME/.elan/env`, or log out and in again. `elan --version` must print a version. elan reads the file `lean-toolchain` and installs Lean 4.37.1 by itself.

On a laptop with an Intel i5-1335U processor and 3 Lean threads, `lake build` took 1 hour 45 minutes and at most 6.3 GB of memory. The folder of the repository then takes about 33 GB if its full path has 38 characters. Every ten further characters add about 1.5 GB, because lake writes full paths into its files. Lean and the download cache take another 4.1 GB in your home folder. Allow 45 GB of free disk space, and more if the path is longer than 90 characters. The time and the memory come from a single run. The figures in this section were measured on the version just before the last proofs were added, so yours may differ a little.

```bash
git clone https://github.com/chenle02/tetromino-deposition-lean
cd tetromino-deposition-lean
lake exe cache get        # installs Lean, downloads Mathlib already compiled
lake build                # checks all proofs
lake env lean Audit.lean  # prints the axioms of the results
```

If you have an archive instead of a clone, unpack it, go into its folder and begin with `lake exe cache get`.

`lake exe cache get` also compiles a small tool of its own. On the same laptop it took a little over 2 minutes and at most 6.7 GB of memory; the time depends on your connection. A first run reports `Decompressed 9211 file(s)` near its end.

`lake build` must end with `Build completed successfully`. The total in its counter grows while it runs and ends at about 29,000. The build prints more than 1,800 warnings of several kinds. Most are about unused code, and some are about deprecated names. They are harmless, and none of them is about `sorry`. The last command must print 33 reports like `'TetrominoDeposition.Endgame.lineOrder' depends on axioms: [propext, Classical.choice, Quot.sound]`. No report may name any other axiom.

If memory is short, let Lean use fewer threads: `LEAN_NUM_THREADS=3 lake build`. If the build is stopped, the same command continues where it ended. The counter then starts at a lower number and old warnings appear again, but finished files are not compiled a second time.

If the last line is not `Build completed successfully`, the build has not finished. A build that fails lists the files that failed and ends with `error: build failed`. The message `Lean exited with code 137` means that Lean was killed, usually because the memory ran out: use fewer threads. A full disk gives different messages, for example `no space left on device`, so look at the free space too. Then run the same command again. If an error stays, please report its lines on the [issue page of this repository](https://github.com/chenle02/tetromino-deposition-lean/issues).

To check a single result, run `lake exe cache get` first and then build its file. This also builds every file that the result needs. For example

```bash
lake build TetrominoDeposition.Mix.SingleVarianceProof
```

On the same laptop this build alone took a little over 28 minutes and at most 4.9 GB of memory, and the folder then took about 16 GB. It also ends with `Build completed successfully`.

You can also run the kernel again over a file that is already built. This command prints nothing when it succeeds:

```bash
lake env leanchecker TetrominoDeposition.Goe.UniverseClosure
```

The script `verify.sh` is the full check that lean-pkg runs. It deletes `.lake/build` and starts from an empty build. You do not need it if the three `lake` commands of the block above that begins with `git clone` succeeded.

## How to read a statement

Begin with [Statement.lean](TetrominoDeposition/Statement.lean). It is short and defines the model with single cells without using any other file of the project: the clocks, the marks, what an arrival does to the heights, and the statement `SingleVariance` of `T:single-variance`. Its proof is `Mix.singleVariance`. The general model with all pieces is in [Graphical/Target.lean](TetrominoDeposition/Graphical/Target.lean).

A file whose name ends in `Target` contains definitions and a statement, a `def … : Prop`. The words "statement only" in it mean that the proof is in another file. The theorem named in the table has that proposition as its type. Many files prove an implication: a "hypothesis" or a "remaining input" there is a proposition that another file proves. The theorems in the tables have no such hypothesis, and `Audit.lean` shows what they rest on.

| Folder | Contents |
|---|---|
| `Graphical`, `Landing` | the model, how a piece lands, the construction from clocks |
| `Cell` | the single cell: passage times, speeds, estimates at a fixed α |
| `Ages`, `Speed`, `Mix` | estimates uniform in α, the Brownian limit at α = 0 |
| `Shells`, `Exchange`, `Gaussian`, `Endgame` | the t^(2/3) order on the line |
| `Ring`, `FiniteRing` | the results on rings. The columns "interact" when some piece in the jar has width at least two or sticks |
| `LineVariance`, `EveryJar` | arbitrary mixtures of pieces on the line |
| `Goe` | the GOE law |
| `Sh`, `Bar`, `TwoPieces` | the supported square and the upright bar |
| `Later` | results of later chapters and the first exit |
| `FixedLine`, `Ordered`, `CountingPath` | steps at a fixed α, ordered paths, a first estimate for one site |

Comments give the chapter of the book and the label of a lemma. In the files on Chapter 20, codes such as `I13`, `J3` or `III.2` name parts of the proofs in the book, and a letter after them (`I13e`) is ours. Other short codes, such as `SQ1 Q4`, `X10`, "unit 7", "row 4", "plan (c)" or "milestone 4", number the steps of our work and carry no further meaning. In the folders `Cell/Edge` and `Mix/Edge` the header of each file gives its number in the order of the argument, for example "module 10".

## Credits

This work builds on the work of others, and we are grateful for it.

- [KPZ scaling for ballistic deposition](https://github.com/jameshstephens/ballistic-kpz/tree/6cb3e62d6407c4e98dd852c9f33c070bc48aac68), a research draft directed by James Stephens, who reports that Astra wrote it, studies ballistic deposition from a flat start. This is the case α = 1 of the model here. The draft proposes the GOE Tracy–Widom limit at one column with convergence of every fixed moment, and a joint limit for the field and profiles. The project reports a Lean formalization of both. It is the development named next.
- The Lean development [ballistic-kpz-lean](https://github.com/jsmorph/ballistic-kpz-lean/tree/eccd6f8729f16c61faf1e19ca3ec20140c895e07) formalizes Theorem 1.1 of the draft directed by James Stephens: for α = 1, the flat one-point law with its variance limit. The project reports that it has also proved joint convergence of the deposition field, the flat profile and the point-source profile (Theorem 40.1 and Corollary 40.2 there). The project reports a kernel replay that includes Theorems 1.1 and 40.1. We built the targets for the flat one-point law at this revision and replayed that proof, including the variance limit, in one Lean kernel.
- [Fluctuations and curvature in planar first-passage percolation](https://hexagonmath.org/2612.02098v1) is a Hexagon preprint of the [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) project, contributed by Scott Armstrong. For the square lattice under its assumptions on the edge weights, it gives an argument for passage-time variance of order n^(2/3) at distance n in every direction and for a uniformly convex limit shape with a C² boundary and Hölder continuous curvature. We use its comparison of the variance with a second difference of the time constant. The project reports that it has formalized its main fluctuation and curvature results in Lean. For its companion work, [From planar first-passage percolation to the directed landscape](https://github.com/scottnarmstrong/FPP-fluctuations/blob/963cdb40fa18cdf38e3c0b30d5dfa6d30d15770d/paper/landscape/landscape.pdf), the project also reports a Lean proof of convergence to the directed landscape under the same weight assumptions. The paper assumes a list of lattice estimates, and the project reports that the Lean development proves them. Armstrong reports that Astra obtained the results and wrote the text at his prompting.

Related work on α = 1:

- The README of the archive [KPZ-universality-history](https://github.com/nitromannitol/KPZ-universality-history/tree/711075142ae68a1b3d25c07e1d08549961c37105) says that Pablo Groisman, Alejandro Ramírez, Santiago Saglietti and Sebastián Zaninovich directed the agents and contributed the draft [KPZ universality for ballistic deposition and convergence to the directed landscape](https://github.com/szaninovich-hub/Ballistic_Deposition_KPZ/tree/3b4e53ec4d46519a7c9bd335cb9e7b80caaabafb). The draft proposes convergence to the directed landscape and joint limits for seed, flat and equilibrium data, with convergence of all moments. For flat data it gives the GOE limit and the variance asymptotic.
- Ahmed Bou-Rabee, Zongrui Yang and Lingfu Zhang directed the agents and released the archive containing the AI-generated text [Ballistic deposition and the directed landscape](https://github.com/nitromannitol/KPZ-universality-history/blob/711075142ae68a1b3d25c07e1d08549961c37105/agents/astra-universality/results/deposition.pdf). It proposes convergence to the directed landscape for a family of models. For ordinary ballistic deposition (their a = 0, our α = 1), it gives the proposed flat limit with all moments and the limiting rescaled variance. Its estimates would also give both bounds of `T:sh-order` for all large t. At α = 1 we could also deduce from them `T:mix-order`, `T:single-variance`, `T:fixed-comparison`, `T:power-velocity`, `T:power-upper`, `T:uniform-lower`, `T:fixed-gain`, `T:position` and `T:fixed-scale`, and, with the comparison in the draft directed by James Stephens, `T:fixed-space`. Chapter 1 of the book gives the places.

We cite the versions of these five works that were available in December 2026.

Two works give speed bounds at α = 1.

- Yanxi Chen, [*Nonuniqueness of stationary laws for pinned ballistic deposition*](https://github.com/yxchen-leo/math/blob/180a4d75f61232e4961570d25d104b8d1c6f6822/preprints/ballistic-deposition/paper.pdf), research manuscript, version 1.0.0, December 2026, considers ballistic deposition on the integer lattice of every dimension d ≥ 1, with heights measured from the height at the origin (the pinned process). Theorem 1.1 states that the time-averaged laws from flat and unit-slope starts have nonempty, disjoint sets of weak limit points, all stationary. The theorem concludes that the pinned process has multiple stationary laws, as S. Chatterjee conjectured (Conjecture 1.4 in [arXiv:2110.10294v3](https://arxiv.org/abs/2110.10294v3)). The proof compares speeds. Yanxi Chen credits two contributions by dzako at Left to Solve ([#277452](https://github.com/lefttosolve2/open-math-agents/pull/277452) and [#337490](https://github.com/lefttosolve2/open-math-agents/pull/337490)) as a basis for this comparison and the strategy in high dimensions. On the line, the computer-assisted estimates in Sections 3.2 and 3.3 put the speed above 49/25 from a flat start and below 74/25 from a start of slope one. These two estimates imply the first bound of `T:power-upper` at α = 1.
- Cyrus White, [*Certified two-sided bounds for the growth speed of 1D ballistic deposition*](https://github.com/whiteshade15/ballistic-deposition-speed-bounds/tree/5faaf70beaa63c21eccf8ddd65684f03c2ce034b), 30 December 2026, gives bounds with computer-checked certificates for the speed from a flat start on the line and for the speed of the maximum on rings of at least 12 sites. The reported interval is [1.973, 2.301] for ordinary ballistic deposition and [3.688, 4.415] for the rule that puts each new height one above the largest of the three old heights. For the supported square of `T:sh-order`, record at each site the top height of the last square whose left edge is there, in units of two rows. Start these heights at zero. They follow this second rule. White's lower bound 1.973 and Yanxi Chen's upper bound 74/25 put the difference in the first bound of `T:power-upper` at α = 1 below 0.987.

Yanxi Chen reports extensive use of OpenAI Codex, and Cyrus White reports that the work was done with AI agents. We have not verified the arguments or the computations of these two works ourselves.

For geometric and more general vertex weights, AI agents directed by Ahmed Bou-Rabee formalized convergence to the directed landscape and the fixed-endpoint variance limit in Lean: Ahmed Bou-Rabee, [*LPP-general-weights: a Lean 4 formalization of the convergence of last-passage percolation with general vertex weights to the directed landscape*](https://github.com/nitromannitol/LPP-general-weights/tree/e63a847128d1f7c585098a06f8c03c1f6274981c), 2026.

In the physics literature L. A. Braunstein and C.-H. Lam study the same mixture of ballistic and random deposition in *Exact scaling in competitive growth models*, Phys. Rev. E 72 (2005), 026128, [doi:10.1103/PhysRevE.72.026128](https://doi.org/10.1103/PhysRevE.72.026128). They write that C. M. Horowitz and E. V. Albano introduced this model in *Dynamic scaling for a competitive growth process: random deposition versus ballistic deposition*, J. Phys. A 34 (2001), 357–364, [doi:10.1088/0305-4470/34/3/303](https://doi.org/10.1088/0305-4470/34/3/303).

Our proof for a fixed α in (0,1] adapts arguments of the draft directed by James Stephens and of the preprint contributed by Scott Armstrong. For the exchange of clocks we follow the deposition draft's adaptation of the planar comparison. The file comments give local credits, and the book gives the references. We follow some of the conventions of ballistic-kpz-lean when stating the model in `Statement.lean`.

The Lean proofs also draw on the following arguments.

- The bound on the length of a backward search adapts the count of ordered paths of M. D. Penrose, *Growth and roughness of the interface for ballistic deposition*, Journal of Statistical Physics 131 (2008), 247–268, [doi:10.1007/s10955-008-9507-1](https://doi.org/10.1007/s10955-008-9507-1).
- S. Chatterjee, *Existence of stationary ballistic deposition on the infinite lattice*, Random Structures & Algorithms 62 (2023), 600–622, [doi:10.1002/rsa.21116](https://doi.org/10.1002/rsa.21116), proves that the differences between neighbouring heights have a translation invariant stationary law with finite first moments. We adapt the comparison of growth with gaps between neighbouring columns from that paper and follow it in using time averages to obtain invariant laws.
- Günter Last and Mathew D. Penrose, *Poisson process Fock space representation, chaos expansion and covariance inequalities*, Probability Theory and Related Fields 150 (2011), 663–690, [doi:10.1007/s00440-010-0288-5](https://doi.org/10.1007/s00440-010-0288-5), give a chaos expansion in terms of iterated difference operators, variance inequalities and covariance identities for functions of a general Poisson process. The book uses their covariance identity for the first two variance bounds in Theorem 1.16. For these two bounds in Lean we reveal the last launches first, which is a fixed-count counterpart of that argument. In counting contacts we use Mecke's insertion formula, as given in their paper.
- D. J. Aldous, *Weak Concentration for First Passage Percolation Times on Graphs and General Increasing Set-valued Processes*, ALEA 13 (2016), 925–940, [doi:10.30757/alea.v13-35](https://doi.org/10.30757/alea.v13-35), studies hitting times of Markov chains. For a continuous-time Markov chain on a finite state space, started at a fixed state, whose expected time to reach a given set is finite from every state and never increases in a step, Aldous bounds the variance of the hitting time by its mean times the largest drop of the expected remaining time in one step. The main result of that paper says when the passage time between two vertices of a finite graph with independent exponential edge times is concentrated. T. Sudijono, *A Linear Variance Bound for Ballistic Deposition*, preprint (2026), [arXiv:2609.24056](https://arxiv.org/abs/2609.24056), proves a deviation bound and a linear upper bound on the height variance for ordinary ballistic deposition in every dimension. The passage-time argument adapts Aldous's martingale and uses Penrose's duality theorem. As in these arguments, we bound the jumps of a conditional mean. In the book we adapt Sudijono's passage-time argument to both contact rules and their mixtures. This gives a second upper bound, with a deviation estimate. The upper bound in Theorem 1.16 comes from the covariance identity. In Lean, for estimates of moments and tails, we fix the end time and bound how much the conditional mean of the final score can jump as we reveal more of the clocks. We also adapt Sudijono's coupling by common clocks, from growing boxes to rings.
- [Two sources and the fluctuation scale in planar first-passage percolation](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b10958366a7a88b980d995d59bd447d2ce92e490/research/archive/20261214T084948Z/growth.pdf), a manuscript of the FPP-fluctuations project, proposes a bound for the fluctuations of passage times over distance s in a planar random metric, on the scale s^(1/3). The bound includes the error in the mean and gives a stretched exponential tail of exponent 3/2. [The project reports](https://github.com/scottnarmstrong/FPP-fluctuations/blob/963cdb40fa18cdf38e3c0b30d5dfa6d30d15770d/README.md#L76) a Lean formalization of this result. The manuscript compares growth from two sources with different starting times, integrates over the difference of the starting times, which acts as a relative price of the two sources, and locates old contacts after a change of the metric. Following that manuscript, we compare two starting points by varying the amount added to one score. We also use its adaptation in Section 3 of the Hexagon preprint contributed by Scott Armstrong. After resampling some clocks, we look for a contact from the original sample near the last contact in the new sample. This idea comes from that manuscript and Section 5 of the Hexagon preprint.
- We follow the draft directed by James Stephens when we subtract the comparison for one starting point, replace increments by Gaussian ones, differentiate twice with respect to the slope and double the time interval. We also follow its choice of scale from the mean change in height at constant drift.
- [A conditional mean test for the directed landscape](https://github.com/scottnarmstrong/FPP-fluctuations/blob/39bc3ad611280f6f114f93600416028a3fe4677a/research/archive/20261213T190401Z/mean.tex), a manuscript of the FPP-fluctuations project, proposes a criterion, under assumed estimates, for convergence of planar first-passage percolation to the directed landscape. It puts prices on finitely many starting points and tests the saving from this choice against one further increment of the passage time. The draft directed by James Stephens credits it for the comparison of maxima with added offers and the use of a second derivative in the slope. For the doubling compare Section 7 of that manuscript.

For ordinary ballistic deposition from a flat start on the line, Penrose gave a logarithmic lower bound on the height variance and Sudijono a linear upper bound. The first two bounds in Theorem 1.16 give these same orders for every jar.

A paper by Le Chen and Fei Pu, [arXiv:2611.23658](https://arxiv.org/abs/2611.23658), studies the Gumbel limit of the maximum of the Airy₁ process. Its Lean companion is [airy1-gumbel-lean](https://github.com/chenle02/airy1-gumbel-lean) by Le Chen. The folder `TetrominoDeposition/Goe/Airy1GumbelContrib` and a few definitions next to it come from this companion. [NOTICE.md](NOTICE.md) lists the files.

Kurt Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, [doi:10.1007/s002200050027](https://doi.org/10.1007/s002200050027), studies a random growth model defined by the largest sum of independent geometric weights along up/right paths, and proves that its fluctuations, suitably scaled, converge in distribution to the Tracy–Widom law of the Gaussian Unitary Ensemble. In the Lean proofs of 1.3 and 1.4, the process with which we compare deposition is a limit of this model with q = 1/2, where we leave out the weight at the starting point.

We adapt arguments from last-passage percolation, the study of such largest sums, to geometric weights. Márton Balázs, Eric Cator and Timo Seppäläinen, *Cube root fluctuations for the corner growth model associated to the exclusion process*, Electron. J. Probab. 11 (2006), 1094–1132, [doi:10.1214/EJP.v11-366](https://doi.org/10.1214/EJP.v11-366), prove for exponential weights with equilibrium boundary conditions that the variance of the last-passage time in a characteristic direction is of order t^(2/3). To prove independence of the increments along a fixed down-right staircase in the stationary model, we adapt their local step. It turns two incoming increments and a weight into two outgoing increments and a reverse weight.

Elnur Emrah, Christopher Janjigian and Timo Seppäläinen, *Optimal-order exit point bounds in exponential last-passage percolation via the coupling technique*, Probab. Math. Phys. 4 (2023), 609–666, [doi:10.2140/pmp.2023.4.609](https://doi.org/10.2140/pmp.2023.4.609), bound the point where a maximizing path leaves the boundary, and give a short proof of an exponential moment identity of E. M. Rains, *A mean identity for longest increasing subsequence problems*, [arXiv:math/0004082](https://arxiv.org/abs/math/0004082). Our exact exponential moment and our bound for the first step of a maximizing path follow their arguments.

Elnur Emrah, Nicos Georgiou and Janosch Ortmann, *Coupling derivation of optimal-order central moment bounds in exponential last-passage percolation*, J. Stat. Phys. 192 (2025), article 24, [doi:10.1007/s10955-025-03402-3](https://doi.org/10.1007/s10955-025-03402-3), bound central moments by coupling the model to versions with stationary increments and prove an upper bound on the left-tail probability with exponent 3/2. For the right tail, Emrah, Georgiou and Ortmann credit the exponential moment argument to Emrah, Janjigian and Seppäläinen in [*Right-tail moderate deviations in the exponential last-passage percolation*](https://arxiv.org/abs/2004.04285). For a fixed pair of endpoints we adapt that argument and the boundary comparison of Emrah, Georgiou and Ortmann for the left tail.

Eric Cator and Leandro P. R. Pimentel, *On the local fluctuations of last-passage percolation models*, Stochastic Process. Appl. 125 (2015), 538–551, [doi:10.1016/j.spa.2014.08.009](https://doi.org/10.1016/j.spa.2014.08.009), prove that on small scales the increments of the Airy₂ process converge after rescaling to Brownian motion of variance rate two. They compare increments in Hammersley's process with stationary increments using the exit points of maximizing paths. Our bound for the increments of the passage when one endpoint moves follows this comparison, which the paper of Balázs, Cator and Seppäläinen also uses in the lattice model.

Sean Groathouse, Christopher Janjigian and Firas Rassoul-Agha, *Non-existence of non-trivial bi-infinite geodesics in geometric last passage percolation*, J. Stat. Phys. 192 (2025), article 81, [doi:10.1007/s10955-025-03462-5](https://doi.org/10.1007/s10955-025-03462-5), prove that, when the vertex weights are independent with a common nondegenerate geometric law, almost surely every bi-infinite geodesic is a horizontal or vertical line. For this they give the local step for geometric weights, prove the exact exponential moment with two boundary parameters, and bound the exit point, following a strategy of Emrah, Janjigian and Seppäläinen. The local step and the exact exponential moment in our Lean proofs agree with those in that paper.

Alexei Borodin, Patrik L. Ferrari and Michael Prähofer, *Fluctuations in the discrete TASEP with periodic initial configurations and the Airy₁ process*, Int. Math. Res. Pap. (2007), rpm002, [arXiv:math-ph/0611071](https://arxiv.org/abs/math-ph/0611071), consider periodic initial configurations and show that the fluctuations of the particle positions are described by the Airy₁ process in the limit of large time. For the flat exclusion process in discrete time we use this limit in the version formalized in airy1-gumbel-lean. Alexei Borodin, Patrik L. Ferrari, Michael Prähofer and Tomohiro Sasamoto, *Fluctuation properties of the TASEP with periodic initial configuration*, J. Stat. Phys. 129 (2007), 1055–1080, [doi:10.1007/s10955-007-9383-0](https://doi.org/10.1007/s10955-007-9383-0), express the joint distributions of particle positions in continuous time as Fredholm determinants and determine the limit of the kernel for certain periodic initial conditions. Our interlacing arrays and their signed weight follow the convention of that paper. Patrik L. Ferrari and Herbert Spohn, *A determinantal formula for the GOE Tracy–Widom distribution*, J. Phys. A 38 (2005), L557–L561, [doi:10.1088/0305-4470/38/33/L02](https://doi.org/10.1088/0305-4470/38/33/L02), prove that a formula found by Sasamoto agrees with the standard expressions for the GOE Tracy–Widom distribution. Our GOE distribution function uses the kernel in their determinant formula.

Everything here rests on Lean and on [Mathlib](https://github.com/leanprover-community/mathlib4), the library of the Lean community.

Amy, the AI research system of Le Chen, did all the work in Lean. [AI-USE.md](AI-USE.md) names the language models and says what was checked.

Developed and verified with [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([doi:10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098)). It keeps the list of our claims in `claims.yaml` and ties each one to a Lean theorem, and `coverage.yaml` does the same for the numbered results of the book. Its receipts record the full build and the axioms of every claim at a fixed commit. They are kept in the folder `.lean-receipts`, which is added in a commit after the one that they describe. Its comparator checks our proofs against a second, separate copy of the statements. `scripts/comparator/README.md` says how this copy was made and how it is compared with the library.

This work was completed in part with resources provided by the [Auburn University Easley Cluster](https://hpc.auburn.edu/hpc/docs/hpcdocs/build/html/easley/intro.html).

## Citing, licence, errors

Please cite the book and this repository, see [CITATION.cff](CITATION.cff). The code is under the [Apache License 2.0](LICENSE). The book has its own licence in its [repository](https://github.com/chenle02/tetromino-deposition). To report an error, use one of the two issue pages named at the top, or write to Le Chen. The most useful report names one Lean statement and says where it differs from the book.
