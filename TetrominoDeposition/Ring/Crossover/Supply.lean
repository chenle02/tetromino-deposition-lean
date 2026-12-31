/- Le Chen. Assembly. T:rc-powers at the type from the exchange table on the line, an input of
T01, proved in another file. The savings come from `Cell.powerUsesSupply` and
`Cell.Edge.edgeChord`. All ring arguments of `crossover_of` are applied here, and the scale, the
velocity and the line bounds come from one choice at each fraction. Book, Chapter 17. -/
module

public import TetrominoDeposition.Ring.Crossover.Closure
public import TetrominoDeposition.Ring.BlockGain.Assembly
public import TetrominoDeposition.Ring.CountRange.Closure
public import TetrominoDeposition.Ring.FixedTable.Closure
public import TetrominoDeposition.Endgame.TtOrderThreeClosure
public import TetrominoDeposition.Cell.PowerUsesClosure
public import TetrominoDeposition.Cell.Edge.Proof

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Cell Endgame

universe u

/-- The exchange table of P:tt-weights at every physical scale, a hypothesis here. -/
def TableInput (α : unitInterval) : Prop :=
  ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{u} α v → S.Physical v →
    ExchangeTable.{u} α (fun n : ℕ => S.W n)

/-- The three inputs of `Endgame.TtOrderThree` at α. -/
def LineInputs (α : unitInterval) : Prop :=
  Ages.SavingBand.{u} α ∧ ZeroSlopeSaving.{u} α ∧ TableInput.{u} α

/-- The two savings are theorems (E:power-saving), so only the table is left. -/
theorem lineInputs (α : unitInterval) (hα : 0 < (α:ℝ)) (h : TableInput.{u} α) :
    LineInputs.{u} α :=
  ⟨savingBand Cell.Edge.edgeChord α hα, zeroSlopeSaving Cell.Edge.edgeChord α hα, h⟩

/-- One physical scale and velocity with the two early bounds, the flat spatial moments, and
T:tt-order in the form used on the ring. -/
theorem line_data (α : unitInterval) (hα : 0 < (α:ℝ)) (h : LineInputs.{u} α) :
    (∃ (S : Shells.Variables.Scales) (v : ℝ → ℝ), S.Physical v ∧
      DirectionBounds.{u} α v S.B ∧ TwoProfileBounds.{u} α S.B) ∧
    FlatSpatialMoments.{u} α ∧ Crossover.FlatOrder.{u} α := by
  obtain ⟨band, zero, table⟩ := h
  obtain ⟨ps, lc⟩ := slopes_cover α hα band
  obtain ⟨pc, lr, ip⟩ := contacts_prices α hα ps lc
  have fm := flat_moments α hα pc (site_recovery α hα ps lc) lr lc
  obtain ⟨v, B, ν, σ, S, -, -, hS, ph, -, -, -, ft, tp, -⟩ := common_scale α hα fm ip zero
  subst hS
  exact ⟨⟨S, v, ph, ft.1, tp⟩, fm, (ttOrderThree α hα band zero table).2.2.2⟩

/-- R8 from the three inputs of T01 at every positive fraction. -/
theorem crossover_of_line (h : ∀ α : unitInterval, 0 < (α:ℝ) → LineInputs.{u} α) :
    Crossover.{u} := by
  have data := fun (α : unitInterval) (hα : 0 < (α:ℝ)) => line_data α hα (h α hα)
  choose S v phys tails profiles using fun α hα => (data α hα).1
  exact crossover_of BlockGain.blockGain CountRange.countRange (fun _ => fixedTable)
    S v phys tails profiles (fun α hα => (pathTest α hα).1)
    (fun α hα => (data α hα).2.1) (fun α hα => (data α hα).2.2)

/-- R8 from the exchange table on the line at every positive fraction. -/
theorem crossoverSupply (h : ∀ α : unitInterval, 0 < (α:ℝ) → TableInput.{u} α) :
    Crossover.{u} :=
  crossover_of_line fun α hα => lineInputs α hα (h α hα)

end TetrominoDeposition.Ring
