/- Le Chen. V.3. Two independent halves and finite search. Book, Chapters 16 and 20. Adapted
from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.PanelBands.Sample
public import TetrominoDeposition.Shells.LineInput.Series
public import TetrominoDeposition.Shells.Interior.SpatialLaw
public import TetrominoDeposition.Shells.Interior.TwinApply
public import TetrominoDeposition.Sh.AnchorCloseTarget
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

universe u

/-- The sampled axis, with square speed and scale. There is no panel estimate in these data. -/
structure World (Ω : Type u) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  read : Ω → AxisZ
  meas : Measurable read
  vel : ℝ → ℝ
  S : Scales
  physical : S.Physical vel
  clocks : Diameter.ClockLaw (law.map read)
  quiet : ∀ t, ∀ᵐ ω ∂law, ∀ z, ¬ Launch (read ω) t z
  support : ∀ᵐ ω ∂law, RegularAxis (read ω) ∧ FiniteSearch (read ω)
  cut : ∀ X, RegularAxis X → Cutting X

namespace World

variable {Ω : Type u} [MeasurableSpace Ω] (D : World Ω)

attribute [instance] prob

abbrev v : ℝ := D.vel 0
abbrev μ := D.law.map D.read
abbrev B : ℝ → ℝ := D.S.B
abbrev W : ℝ → ℝ := D.S.W

instance : IsProbabilityMeasure D.μ :=
  (Measure.isProbabilityMeasure_map_iff D.meas.aemeasurable).mpr inferInstance

lemma transport {E : Set AxisZ} (h : MeasurableSet E) :
    D.μ.real E = D.law.real {ω | D.read ω ∈ E} :=
  congrArg ENNReal.toReal (Measure.map_apply D.meas h)

end World

open Graphical PanelBands

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ}

def world (hN : Clocks P N) (hs : S.Physical g) : World (Ω × Ω) where
  law := P.prod P
  prob := inferInstance
  read := sample N
  meas := (gridData hN).pres.measurable
  vel := g
  S := S
  physical := hs
  clocks := by rw [(gridData hN).pres.map_eq]; exact PanelBands.clockLaw hN
  quiet := quiet_line (Anchor.full_marked hN)
  support := by
    have h := Cell.search_event hN
    filter_upwards [(gridData hN).reg, Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with w hr h₁ h₂
    exact ⟨hr,LineInput.finite_pair h₁.1.1 h₂.1.1 h₁.2 h₂.2⟩
  cut := fun X _ => CuttingPlanarity.cutting X

lemma world_law (hN : Clocks P N) (hs : S.Physical g) :
    (world hN hs).μ = PanelBands.law P N :=
  (gridData hN).pres.map_eq

end TetrominoDeposition.Sh.SquareClose
