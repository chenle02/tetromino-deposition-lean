/- Le Chen. The two theorems from the price identity (X02), a hypothesis here, proved in another
file. The lines (X09), the options (X08) and the matching (X10) give the exchange table; the table
gives T:tt-order on the line and T:rc-powers on the ring. Book, Chapters 16 and 17. -/
module

public import TetrominoDeposition.Endgame.TableClosure
public import TetrominoDeposition.Endgame.TtOrderThreeClosure
public import TetrominoDeposition.Exchange.OptionsMany
public import TetrominoDeposition.Exchange.MatchProof
public import TetrominoDeposition.Exchange.Radii.Assembly
public import TetrominoDeposition.Exchange.Radii.Lists
public import TetrominoDeposition.Shells.Lines.Same
public import TetrominoDeposition.Cell.PowerUsesClosure
public import TetrominoDeposition.Cell.Edge.Proof
public import TetrominoDeposition.Ring.Crossover.Supply

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame.Integration

open Cell

/-- X11 without hypotheses: the options (X08) and the matching (X10) are theorems. -/
theorem radii : Exchange.RadiiSupply :=
  Exchange.Radii.radii_of Exchange.manySupply Exchange.Match.matchSupply
    Exchange.Radii.listSupply

/-- The exchange table at every positive fraction and every physical scale of a common
velocity, from X02. The two savings are theorems (E:power-saving). -/
theorem table (x02 : Exchange.PriceIdentitySupply.{0}) (α : unitInterval) (hα : 0 < (α:ℝ)) :
    Ring.TableInput.{0} α :=
  tableSupply x02 Shells.Lines.linesSupply radii α hα (savingBand Edge.edgeChord α hα)
    (zeroSlopeSaving Edge.edgeChord α hα)

/-- T:tt-order at every positive fraction, from X02. -/
theorem order (x02 : Exchange.PriceIdentitySupply.{0}) (α : unitInterval) (hα : 0 < (α:ℝ)) :
    TtOrderAt.{0} α :=
  ttOrderThree α hα (savingBand Edge.edgeChord α hα) (zeroSlopeSaving Edge.edgeChord α hα)
    (table x02 α hα)

/-- T:rc-powers, from X02. -/
theorem crossover (x02 : Exchange.PriceIdentitySupply.{0}) : Ring.Crossover.{0} :=
  Ring.crossoverSupply (table x02)

end TetrominoDeposition.Endgame.Integration
