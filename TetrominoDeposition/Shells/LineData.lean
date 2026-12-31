/-
Le Chen. Assembly of the exchange table: all inputs of the shell estimates on one marked clock
space at one physical scale, from the slab costs (H08) and the closed units H09–H14. Book,
Chapter 16 (Sections S1–S7).
-/
module

public import TetrominoDeposition.Shells.Costs.Closure
public import TetrominoDeposition.Shells.Costs.Forms
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.Diameter.BinsClosure
public import TetrominoDeposition.Shells.OrdinarySupplyClosure
public import TetrominoDeposition.Shells.Repeat.Closure
public import TetrominoDeposition.Shells.GainClosure
public import TetrominoDeposition.Shells.SelectedInputs.FixedClosure
public import TetrominoDeposition.Shells.SelectedInputs.HeightsClosure
public import TetrominoDeposition.Shells.Physical.Closure
public import TetrominoDeposition.Shells.Count.Proof
public import TetrominoDeposition.Shells.Dual.StandingClosure
public import TetrominoDeposition.Shells.Dual.Proof
public import TetrominoDeposition.Shells.HistoryJoin.Closure
public import TetrominoDeposition.Shells.Tilted.UniformTilt
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.LineInput.Closure
public import TetrominoDeposition.Ring.Join.Long
public import TetrominoDeposition.Cell.DeficitClosure
public import TetrominoDeposition.Cell.CertificateClosure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells

open Graphical (Counts)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The outputs of the shell sections that the exchange table uses, for the clocks of one
space at one scale. -/
structure LineData (P : Measure Ω) (N : Ω → Counts) (B : Ω → Cell.Bits) (S : Scales)
    (v : ℝ → ℝ) : Prop where
  slab : Costs.SlabCosts (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S v
  ordinary : Diameter.Ordinary (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S (v 0)
  gain : Diameter.ConfinedGain ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))) S
    (v 0)
  count : Count.Estimate.{u} (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B))
    ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) S (v 0)
  shells : Physical.ShellsOutput P (Cell.stored N B) S (v 0)
  diameter : Physical.DiameterOutput ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) S
  inside : Interior.Inside ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) S
  common : Selected.Common (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S

/-- They hold on every marked clock space at every physical scale of the common velocity. -/
theorem line_data {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (cv : Cell.CommonVelocityOn.{u} α v) (ph : S.Physical v)
    (fm : Cell.FlatSpatialMoments.{u} α) (ft : Cell.FixedTailBounds.{u} α v S.B)
    (tp : Cell.TwoProfileBounds.{u} α S.B) (dir : Ring.Join.Directions.{u} α (v 0) S.B)
    (short : Cell.ShortfallInputs.{u} α S.B) (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Cell.Bits) (hm : MarkedClocks α P N B) : LineData P N B S v := by
  have hα' : 0 < α := hα
  have e : Cell.velocity P N (Cell.marks ∘ B) = v := cv Ω P N B hm
  subst e
  have slab := Costs.costSupply lineInput axisShift Ring.joins Cell.scoreDeficit historyJoin
    Tilted.tilted Diameter.physicalBins Dual.dualStanding Dual.deterministicDual α hα _ cv S ph
    ft dir Ω P N B hm
  have inner := slab.interior hm ph
  have clock := clockLawSupply axisShift α Ω P N B hm
  obtain ⟨-,ord,pair⟩ := ordinarySupply α hα' Ω P N B hm S ph inner
  have bins : Diameter.Bins (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S
      (Cell.velocity P N (Cell.marks ∘ B) 0) := by
    obtain ⟨-,t₀,C,c,hC,hc,h⟩ := ft
    exact Diameter.physicalBins lineInput α hα' Ω P N B hm S _ ph t₀ C c hC hc (h Ω P N B hm).1
  obtain ⟨-,gain,force⟩ := gainSupply α hα' Ω P N B hm S ph inner bins
    (Repeat.repeatSupply α hα' Ω P N B hm S ph inner) short
  obtain ⟨h1,h2,⟨-,-,-,-,h3⟩,-,-,-,h4⟩ := Physical.physicalShells lineInput α hα' Ω P N B hm S ph
    (slab.line hm) clock ord bins gain pair force inner
    (SelectedInputs.physicalFixed α hα _ S cv ph ft tp Ω P N B hm)
    (SelectedInputs.physicalHeights lineInput α hα' fm Ω P N B hm)
  have ms : Measurable (Cell.stored N B) := Cell.stored_meas hm
  have law : (P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B)) =
      (P.map (Cell.stored N B)).prod (P.map (Cell.stored N B)) :=
    (Measure.map_prod_map P P ms ms).symm
  exact ⟨slab,ord,gain,Count.conditionalCount Cell.certificateComparison lineInput α hα' Ω P N B
    hm S ph (law ▸ clock) bins (law ▸ gain) inner,h1,h2,h4,h3⟩

end TetrominoDeposition.Shells
