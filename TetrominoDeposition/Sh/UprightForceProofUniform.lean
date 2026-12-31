/-
Le Chen. T:sh-order, I10f. The doubled clock law is common to all realizations. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofLinks
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Repetition (copies marked)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω' → Counts}

theorem same_law (hn : Clocks P N) (hm : Clocks Q M) :
    (P.prod P).map (copies N) = (Q.prod Q).map (copies M) := by
  have hf : Measurable (fun p : Counts × Cell.Bits => Cell.fieldOf p.1 p.2) :=
    Measurable.of_eval fun p => ((Cell.stream_measurable p.2).eval (a := p.1))
  have h : P.map (Cell.stored N (fun _ => full)) = Q.map (Cell.stored M (fun _ => full)) :=
    ((Cell.input_law (marked hn) (marked hm)).comp (Cell.store_meas.comp hf)).map_eq
  have mN := Cell.stored_meas (marked hn)
  have mM := Cell.stored_meas (marked hm)
  unfold copies
  rw [← Measure.map_prod_map P P mN mN, ← Measure.map_prod_map Q Q mM mM, h]

lemma links_prob {a t v r : ℝ} {I I' J : Set ℤ} {E : Set AxisZ}
    (hn : Clocks P N) (hE : Reads (Links a t v r I I' J) E) :
    ((P.prod P).map (copies N)).real E =
      (P.prod P).real {w | Links a t v r I I' J (copies N w)} := by
  have mN := Cell.stored_meas (marked hn)
  have mf : Measurable (copies N) := mN.prodMap mN
  rw [map_measureReal_apply mf hE.1]
  exact measureReal_congr ((Slab.model hn).regular.mono fun _ hω => hE.2 _ hω)

end TetrominoDeposition.Sh.Upright.Forcing
