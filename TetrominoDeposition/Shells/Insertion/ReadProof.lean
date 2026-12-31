/-
Le Chen. S6 insertion. The same local law at every translate. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadMap
public import TetrominoDeposition.Shells.Insertion.Local
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

lemma reader_law {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) (b : Band) (_hb : 0 < b.span) (o : Origin) :
    let Q := P.map (Cell.stored N B)
    (Q.prod Q).map (reader b o) = localLaw (Q.prod Q) reader b := by
  let Q := P.map (Cell.stored N B)
  let R := P.map (Cell.clocksOf N B)
  have hn : MeasurePreserving natRecord Q R := by
    refine ⟨natRecord_meas,?_⟩
    unfold Q R
    rw [Measure.map_map natRecord_meas (Cell.stored_meas h)]
    have he : natRecord ∘ Cell.stored N B = Cell.clocksOf N B := by
      funext ω z t
      simp [Function.comp_def,Cell.stored,natRecord,Cell.storeField]
    rw [he]
  have ha : MeasurePreserving axis (Q.prod Q) (R.prod R) := hn.prod hn
  let g := decode b ∘ signal b
  have hg : Measurable g := (decode_meas b).comp (signal_meas b)
  have hm (p : Origin) : (Q.prod Q).map (reader b p) = (R.prod R).map g := by
    have hp : MeasurePreserving (frame p ∘ axis) (Q.prod Q) (R.prod R) :=
      (frame_law h p).comp ha
    change (Q.prod Q).map (g ∘ (frame p ∘ axis)) = _
    rw [← Measure.map_map hg hp.measurable,hp.map_eq]
  exact (hm o).trans (hm (0,0)).symm

end TetrominoDeposition.Shells.Insertion
