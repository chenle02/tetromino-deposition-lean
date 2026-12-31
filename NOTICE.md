# Notice

Copyright 2026 Le Chen. Licensed under the Apache License, Version 2.0, see [LICENSE](LICENSE).
The book is not part of this repository. It is in [tetromino-deposition](https://github.com/chenle02/tetromino-deposition), under its own licence.

## Adapted files

These files contain code from [airy1-gumbel-lean](https://github.com/chenle02/airy1-gumbel-lean) by Le Chen, the Lean companion
to a paper by Le Chen and Fei Pu, [arXiv:2611.23658](https://arxiv.org/abs/2611.23658), Apache License 2.0, at commit
`3ede111e78e8b55f663a308de0329c5fede96eae`, changed for Lean 4.37.1. Each file says what it takes.
The licence, notice and citation file in [TetrominoDeposition/Goe/Airy1GumbelContrib/](TetrominoDeposition/Goe/Airy1GumbelContrib/) are unchanged copies from that project at that commit.
They speak of that project, so they also name files and packages that are not here, and the paper that they mention is the one above.

- [Goe/Airy1GumbelContrib/Airy/Airy.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/Airy.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryAsymptotics.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryAsymptotics.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryBessel.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryBessel.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryBesselExtra.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryBesselExtra.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryContour.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryContour.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryIdentity.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryIdentity.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryODE.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryODE.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryReal.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryReal.lean)
- [Goe/Airy1GumbelContrib/Airy/AiryUniqueness.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/AiryUniqueness.lean)
- [Goe/Airy1GumbelContrib/Airy/BesselK13.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/Airy/BesselK13.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/AiryExtendedPath.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/AiryExtendedPath.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/BoxCdf.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/BoxCdf.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/FlatTasep.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/FlatTasep.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/FredholmSeries.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/FredholmSeries.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/TasepBinomial.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/TasepBinomial.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/TasepKernel.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/TasepKernel.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/TasepSaddle.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/TasepSaddle.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/TasepScaling.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/TasepScaling.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/TasepSignedArray.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/TasepSignedArray.lean)
- [Goe/Airy1GumbelContrib/FddMeasure/TasepTransition.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FddMeasure/TasepTransition.lean)
- [Goe/Airy1GumbelContrib/FredholmDet/Hadamard.lean](TetrominoDeposition/Goe/Airy1GumbelContrib/FredholmDet/Hadamard.lean)
- [Goe/FlatAiryDefs.lean](TetrominoDeposition/Goe/FlatAiryDefs.lean)
- [Goe/FlatTasepCdfDefs.lean](TetrominoDeposition/Goe/FlatTasepCdfDefs.lean)
- [Goe/FlatTasepDefs.lean](TetrominoDeposition/Goe/FlatTasepDefs.lean)
- [Goe/FlatTasepSeriesProof.lean](TetrominoDeposition/Goe/FlatTasepSeriesProof.lean)
- [Goe/FlatTasepSeriesTarget.lean](TetrominoDeposition/Goe/FlatTasepSeriesTarget.lean)
- [Goe/GoeCdfContinuous.lean](TetrominoDeposition/Goe/GoeCdfContinuous.lean)

`FredholmDet/Hadamard.lean` in that folder paraphrases parts of [rmt-foundations-lean](https://github.com/chenle02/rmt-foundations-lean)
(Apache License 2.0, same author), a Lean library on random matrices.

## Dependencies

Lean 4 and Mathlib (Apache License 2.0) and the packages that Mathlib needs, at the commits in `lake-manifest.json`. They are not included here.
