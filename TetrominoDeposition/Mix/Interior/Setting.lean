/-
Le Chen. Proof: the film of one diagram as `Shells.Diameter.Data`. At
every fraction the fixed-fraction development gives a scale and its estimates. The uniform
proofs use only the law, the regular records, the cutting of paths and the two transfers of
this structure; its scale and constants, which depend on the fraction, enter no bound. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.InsideTarget
public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Shells.Interior.InteriorMain
import TetrominoDeposition.Shells.Interior.BandProof
import TetrominoDeposition.Shells.LineData
import TetrominoDeposition.Endgame.Table.Scale
import TetrominoDeposition.Endgame.TtOrderThreeClosure
import TetrominoDeposition.Cell.PowerUsesClosure
import TetrominoDeposition.Cell.Edge.Proof

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Shells
open Shells.Interior (Quiet SpatialLaw)

universe v

/-- The film of X with the facts of the fixed-fraction development that hold for its law. -/
structure FilmData {S : Type v} [MeasurableSpace S] (X : Diagram S) where
  data : Diameter.Data (S × S)
  law : data.law = X.law.prod X.law
  read : data.read = film X
  speed : data.v = filmSpeed X
  quiet : Quiet data
  space : SpatialLaw data.μ
  crossings : CrossingTransfer data.μ data.v
  spacing : SpacingTransfer data.μ data.v

namespace FilmData

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} (D : FilmData X)

lemma law_eq : D.data.μ = filmLaw X := by
  rw [Diameter.Data.μ, D.law, D.read, filmLaw]

end FilmData

/-- Every diagram has such data. -/
theorem film_data {S : Type v} [MeasurableSpace S] (X : Diagram S) : Nonempty (FilmData X) := by
  have := X.prob
  have hα' : 0 < X.α := X.pos
  have band := Cell.savingBand Cell.Edge.edgeChord.{v} X.α X.pos
  have zero := Cell.zeroSlopeSaving Cell.Edge.edgeChord.{v} X.α X.pos
  obtain ⟨fm, -, ip⟩ := Endgame.moments_weights X.α X.pos band
  obtain ⟨v, B, -, -, T, cv, -, -, ph, -⟩ := Endgame.common_scale X.α X.pos fm ip zero
  obtain ⟨ft, -, dir, short⟩ := Endgame.scale_inputs X.α X.pos fm ip zero cv ph
  have hm := X.clocks
  have e : Cell.velocity X.law X.N (Cell.marks ∘ X.B) = v := cv S X.law X.N X.B hm
  subst e
  have slab := Costs.costSupply lineInput axisShift Ring.joins Cell.scoreDeficit historyJoin
    Tilted.tilted Diameter.physicalBins Dual.dualStanding Dual.deterministicDual X.α X.pos _ cv T
    ph ft dir S X.law X.N X.B hm
  have inner := slab.interior hm ph
  have clock := clockLawSupply axisShift X.α S X.law X.N X.B hm
  obtain ⟨-, ord, -⟩ := ordinarySupply X.α hα' S X.law X.N X.B hm T ph inner
  have bins : Diameter.Bins (X.law.prod X.law) (film X) T
      (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) := by
    obtain ⟨-, t₀, C, c, hC, hc, h⟩ := ft
    exact Diameter.physicalBins lineInput X.α hα' S X.law X.N X.B hm T _ ph t₀ C c hC hc
      (h S X.law X.N X.B hm).1
  obtain ⟨-, gain, -⟩ := gainSupply X.α hα' S X.law X.N X.B hm T ph inner bins
    (Repeat.repeatSupply X.α hα' S X.law X.N X.B hm T ph inner) short
  have hg := Cell.stored_meas hm
  let D : Diameter.Data (S × S) := {
    law := X.law.prod X.law
    prob := inferInstance
    read := film X
    meas := hg.prodMap hg
    vel := Cell.velocity X.law X.N (Cell.marks ∘ X.B)
    S := T
    input := ⟨ph, clock, ord, bins, gain⟩
    support := lineInput.{v}.2.2 X.α hα' S X.law X.N X.B hm
    cut := fun Y hY => (lineInput.{v}.2.1 Y hY).1 }
  have hμ : (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) = D.μ :=
    Measure.map_prod_map X.law X.law hg hg
  have h := Shells.Interior.bandTransfers Cell.certificateComparison lineInput X.α hα' S X.law X.N
    X.B hm
  have hs := Shells.Interior.spatial_law hm
  rw [hμ] at hs
  simp only [hμ] at h
  exact ⟨⟨D, rfl, rfl, rfl, Shells.Interior.quiet_line hm, hs, h.1, h.2⟩⟩

/-- From some age on, common to all diagrams, the scale is above any given number. -/
theorem large_scale (h : UniformScale.{v}) (R : ℝ) : ∃ t₁ : ℝ, 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      R ≤ A := by
  obtain ⟨c, q, s₀, hc, hq, hs₀, h⟩ := h
  obtain ⟨T, hT⟩ := (((tendsto_rpow_atTop hq).const_mul_atTop hc).eventually_ge_atTop
    R).exists_forall_of_atTop
  refine ⟨max s₀ T, hs₀.trans (le_max_left _ _), fun S _ X t A ht hA => ?_⟩
  exact (hT t ((le_max_right _ _).trans ht)).trans
    ((h S X t ((le_max_left _ _).trans ht)).2 A hA).1

end TetrominoDeposition.Mix.Interior
