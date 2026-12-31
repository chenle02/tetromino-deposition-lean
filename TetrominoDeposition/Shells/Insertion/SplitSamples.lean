/-
Le Chen. S6 insertion. Exchange on two independent marked axes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitSwitch
public import TetrominoDeposition.Shells.Interior.SpatialLaw
public import TetrominoDeposition.Cell.CombineLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

open Cell (stored)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits} {α : unitInterval}

lemma swapped_law (h : MarkedClocks α P N B) (b : Band) (o : Origin) :
    let Q := P.map (stored N B)
    let μ := Q.prod Q
    MeasurePreserving (swapped b o) (μ.prod μ) μ := by
  let Q := P.map (stored N B)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    (Cell.stored_meas h).aemeasurable).mpr inferInstance
  have hp (e : Bool) : MeasurePreserving (Prod.fst ∘ Selected.patchChain (cuts b o e))
      (Q.prod Q) Q :=
    measurePreserving_fst.comp (Selected.patchChain_law h _)
  exact ((hp true).prod (hp false)).comp (Cell.pair_by_side Q Q Q Q)

lemma silent_ae (h : MarkedClocks α P N B) (b : Band) (o : Origin) :
    ∀ᵐ w ∂P.prod P, Silent b o (Prod.map (stored N B) (stored N B) w) := by
  filter_upwards [Interior.quiet_line h o.1,Interior.quiet_line h (o.1+b.span)]
    with w h₁ h₂ t ht
  rcases ht with rfl|rfl
  · exact h₁
  · exact h₂

lemma swapped_ae (h : MarkedClocks α P N B) {b : Band} (hb : 0 < b.span) (o : Origin) :
    let f := Prod.map (stored N B) (stored N B)
    ∀ᵐ w ∂(P.prod P).prod (P.prod P),
      let X := f w.1
      let Y := f w.2
      let Z := swapped b o (X,Y)
      RegularAxis X ∧ RegularAxis Y ∧ RegularAxis Z ∧ Exchange b o X Y Z := by
  have hf := (Cell.pair_by_side P P P P).quasiMeasurePreserving
  have ht := Selected.safe_pair_ae h
  have hq := silent_ae h b o
  filter_upwards [hf.ae (Measure.quasiMeasurePreserving_fst.ae ht),
    hf.ae (Measure.quasiMeasurePreserving_snd.ae ht),
    Measure.quasiMeasurePreserving_fst.ae hq,Measure.quasiMeasurePreserving_snd.ae hq]
    with w hp hn hx hy
  refine ⟨hp.1.axis hn.1,hp.2.1.axis hn.2.1,swapped_exchange hb ?_ hx hy⟩
  intro e
  cases e
  · exact hn
  · exact hp

end Split

end TetrominoDeposition.Shells.Insertion
