/-
Le Chen. Transfer of the simultaneous confined connection event. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Connections
public import TetrominoDeposition.Ring.ConfinedLaw.Events
public import TetrominoDeposition.Ring.ConfinedLaw.LocalLaw
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Confined

/-- The event is fixed before the period and law. The two ring words
read the same marked increments, including for intervals crossing zero. -/
theorem confinedLaw.{u} : ConfinedLaw.{u} := by
  intro a d i j h s t hst I J line
  have me := connections_meas I J h s t
  have hl := connections_iff I J h s t
  refine ⟨_,me,hl,?_⟩
  intro L _ hL hinj w small large
  have hr := transfer_event hst hL hinj hl
  refine ⟨hr,fun α _ => ⟨Cell.bits_exist α,?_⟩⟩
  intro S T _ _ P Q _ _ N B M D hn hm
  exact connection_events L I J h s t me hl hr hn hm (localData_law hinj s t hn hm)

end TetrominoDeposition.Ring
