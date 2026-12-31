/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.CandidateRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

abbrev ThreeMarks := (Bits × Bits) × Bits
abbrev SplitMarks := ((Bits × Bits) × Bits × Bits) × Bits

def threeLaw (α β δ : unitInterval) : Measure ThreeMarks :=
  ((coinLaw α).prod (coinLaw β)).prod (coinLaw δ)

def marksSplitLaw (α β δ : unitInterval) : Measure SplitMarks :=
  let M := (coinLaw α).prod (coinLaw β)
  (M.prod M).prod (coinLaw δ)

def splitAtMask (K : Bits) (x : ThreeMarks) : SplitMarks :=
  (((compress K true x.1.1,compress K true x.1.2),
    (compress K false x.1.1,compress K false x.1.2)),compress K false x.2)

lemma marks_at (α β δ : unitInterval) {K : Bits} (h : richMask K) :
    MeasurePreserving (splitAtMask K) (threeLaw α β δ) (marksSplitLaw α β δ) :=
  (((pair_by_side (coinLaw α) (coinLaw α) (coinLaw β) (coinLaw β)).comp
    ((compress_pair h α).prod (compress_pair h β))).prod (compress_law h false δ))

lemma splitAtMask_meas :
    Measurable (fun p : (Counts × Bits) × ThreeMarks => splitAtMask p.1.2 p.2) := by
  have hm (e : Bool) : Measurable fun p : (Counts × Bits) × ThreeMarks =>
      (compress p.1.2 e p.2.1.1,compress p.1.2 e p.2.1.2) :=
    ((compress_meas e).comp (measurable_fst.snd.prodMk measurable_snd.fst.fst)).prodMk
      ((compress_meas e).comp (measurable_fst.snd.prodMk measurable_snd.fst.snd))
  exact ((hm true).prodMk (hm false)).prodMk
    ((compress_meas false).comp (measurable_fst.snd.prodMk measurable_snd.snd))

end TetrominoDeposition.Cell
