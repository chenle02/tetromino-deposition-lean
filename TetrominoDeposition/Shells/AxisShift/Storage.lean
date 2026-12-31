/-
Le Chen. Transfer of the field reader to signed storage. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShiftTarget
public import TetrominoDeposition.Cell.AxisTarget
public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Shells.AxisShift

open Cell (RecordZ AxisZ ClockField Axis storeField)
open Graphical (Counts regular)

/-- Total on the whole coordinate space, exact on every stored field. -/
def decode (x : RecordZ) : ClockField := fun p t => (x p t).toNat

lemma decode_store (x : ClockField) : decode (storeField x) = x := by
  funext p t
  simp only [decode, storeField, Int.toNat_natCast]

lemma decode_meas : Measurable decode :=
  Measurable.of_eval fun p => Measurable.of_eval fun t =>
    (measurable_of_countable Int.toNat).comp ((measurable_pi_apply t).comp (measurable_pi_apply p))

def liftReader (C : ℝ → ℤ → Axis → Axis) (a : ℝ) (d : ℤ) : AxisZ → AxisZ :=
  Prod.map storeField storeField ∘ C a d ∘ Prod.map decode decode

lemma lift_meas {C : ℝ → ℤ → Axis → Axis}
    (hm : Measurable (fun w : ℝ × ℤ × Axis => C w.1 w.2.1 w.2.2)) :
    Measurable (fun w : ℝ × ℤ × AxisZ => liftReader C w.1 w.2.1 w.2.2) := by
  have h : Measurable (fun w : ℝ × ℤ × AxisZ =>
      (w.1, w.2.1, Prod.map decode decode w.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((decode_meas.prodMap decode_meas).comp measurable_snd.snd))
  exact (Cell.store_meas.prodMap Cell.store_meas).comp (hm.comp h)

lemma field_paths_of_regular {n : Counts} (hn : regular n) (b : Cell.Bits) :
    Cell.ClockPaths (Cell.fieldOf n b) := by
  intro p
  have h := ((Cell.decomposition n hn b).2 p.2).1 p.1
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma lift_store (C : ℝ → ℤ → Axis → Axis) (a : ℝ) (d : ℤ) (x : Axis) :
    liftReader C a d (storeField x.1,storeField x.2) =
      (storeField (C a d x).1,storeField (C a d x).2) := by
  change Prod.map storeField storeField (C a d (decode (storeField x.1),
    decode (storeField x.2))) = _
  exact congrArg (fun y => Prod.map storeField storeField (C a d y))
    (Prod.ext (decode_store x.1) (decode_store x.2))

lemma lift_preserving {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) (C : ℝ → ℤ → Axis → Axis) (a : ℝ) (d : ℤ)
    (hc : let Q := P.map (Cell.clocksOf N B)
          MeasurePreserving (C a d) (Q.prod Q) (Q.prod Q)) :
    let R := P.map (Cell.stored N B)
    MeasurePreserving (liftReader C a d) (R.prod R) (R.prod R) := by
  let Q := P.map (Cell.clocksOf N B)
  let R := P.map (Cell.stored N B)
  have hs : MeasurePreserving storeField Q R :=
    ⟨Cell.store_meas,Measure.map_map Cell.store_meas (Cell.clocks_meas h)⟩
  have hu : MeasurePreserving decode R Q := by
    refine ⟨decode_meas,?_⟩
    rw [← hs.map_eq, Measure.map_map decode_meas Cell.store_meas]
    have he : decode ∘ storeField = id := funext decode_store
    rw [he,Measure.map_id]
  exact (hs.prod hs).comp (hc.comp (hu.prod hu))

end TetrominoDeposition.Shells.AxisShift
