/-
Le Chen. Second statement. Proof of `OperationsSupply`. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsLaws

@[expose] public section

open MeasureTheory

namespace TetrominoDeposition.Exchange

open Shells

/-- One translation, one good set and one family of exchanges and fillings for all clock laws. -/
theorem operationsSupply.{u} : OperationsSupply.{u} := by
  obtain ⟨C,hm,hC,hl⟩ := axisShift.{u}
  refine ⟨C,hm,hC,fun A => ⟨_,_,_,Ops.operations hC hm A,?_⟩⟩
  intro α Ω _ P _ N B h Q
  have hs := Cell.stored_meas h
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hf : MeasurePreserving (Cell.stored N B) P Q := ⟨hs,rfl⟩
  have hff := hf.prod hf
  obtain ⟨μ,h1,h2,h3⟩ := Ops.chosen (P := P.prod P) hff.measurable
    ((AxisShift.quiet_pair h 0).mono fun _ k => k.1) fun t => (AxisShift.quiet_pair h t).mono fun _ k => k.2
  rw [hff.map_eq] at h2
  have hd := (Cell.deterministicExchanges.{u}.2 α Ω P N B h).2.1
  exact ⟨μ,h1,h2,fun τ _ => Ops.laws hC hm A
    ⟨⟨measurable_subtypeVal,h2⟩,h3,fun a d => (hl α Ω P N B h a d).1,fun b => (hd b).1,
      fun b => (hd b).2⟩ τ⟩

end TetrominoDeposition.Exchange
