# Port of the decay bound for the Airy function

Source: `airy1-gumbel-lean` at `3ede111e78e8b55f663a308de0329c5fede96eae`, under `contrib/Airy1GumbelContrib`.
General conventions, credits and versions are in
[PORT-NOTES.md](PORT-NOTES.md) and [NOTICE.md](NOTICE.md).

The purpose is `airyAiReal_le`: Ai(x) ≤ C x^(-1/4) exp(-(2/3) x^(3/2)) for x ≥ 1, with
`airyAiReal_pos_of_nonneg`: Ai(x) > 0 for x ≥ 0. They are for the proof of `Continuous goeCdf`.

| Module | Retained | Changes after the import lines |
|---|---|---|
| `Airy/BesselK13` | all | none; import change 3 |
| `Airy/AiryBesselExtra` | `Airy/AiryBessel` 1–850; 851–915 are in `Airy/AiryBessel` | one proof line, below |
| `Airy/AiryAsymptotics` | all | none |
| `Airy/AiryUniqueness` | all | none |
| `Airy/AiryIdentity` | all | none |

A script compared the text after the import lines with the source. Every declaration, statement and
docstring is the same. A blank line at the end of `Airy/AiryAsymptotics` is dropped. The three changes are:

1. `Airy/AiryBesselExtra`, source line 259, inside one proof: `Real.exp_nat_mul |t| k` is now
   `Real.exp_natCast_mul k |t|`. Mathlib renamed the lemma and exchanged its explicit arguments.
2. `Airy/AiryUniqueness` has the extra import `Mathlib.Analysis.Calculus.Deriv.Prod`. The file no longer
   reaches `HasDerivAt.prodMk` through its other imports.
3. `Airy/BesselK13` imported `Gaussian/MillsRatio` and uses none of its declarations. That file is not
   ported. Its four Mathlib imports that `Airy/BesselK13` did not have are listed there instead.

Warnings: three, all in `Airy/AiryBesselExtra`, for a `try ring` with no goal left. No heartbeat option is
set in the five files.
