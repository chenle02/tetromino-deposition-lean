/-
Le Chen. T:independence, Book, Chapter 2.
-/
module

public import TetrominoDeposition.Later.Basic.Target
import TetrominoDeposition.Later.Basic.Independence.Clocks

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Later.Basic

/-- The Poisson model has independent column paths precisely in the
single-column case. At a fixed positive count, joint independence fails
even for those jars. -/
theorem ringIndependence.{u} : RingIndependence.{u} := by
  intro L _ μ _ ha
  refine ⟨Columns.mass_eq μ, Columns.mass_zero, ?_⟩
  intro S _ P _
  exact ⟨fun _ _ hn hg hi => Columns.clocks ha hn hg hi,
    fun _ hn _ _ hr => Columns.fixed ha hn hr⟩

end TetrominoDeposition.Later.Basic
