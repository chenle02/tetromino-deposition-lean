/-
Le Chen. Shell variables, exceptional radii and path bounds. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Assemble
public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

/-- S1, conditional on the ordinary line input, the physical scales
and the one-slab and shape estimates for the actual velocity. No
assigned or joint bounds are inputs. All path conclusions hold on
the very same support and use the same family of shell readers. -/
theorem conditionalShells.{u} : ConditionalShells.{u} := by
  intro line α _ Ω _ P _ N B clocks f V S phys cost d e p hd hde _
  obtain ⟨B₀,hB,slab⟩ := cost
  obtain ⟨J,hJ,hr⟩ := large_J phys B₀
  obtain ⟨ε,hε,hε',ht⟩ := small_eps hJ
  obtain ⟨F,hF,slab'⟩ := slab ε hε hε'
  obtain ⟨C,m,E,supplied⟩ := supply slab'
  obtain ⟨ρ₀,hρ₀,h⟩ := usable_of_slab phys hF (Cell.cell_even clocks) supplied
    (fun X hx => (line.2.1 X hx).1) hd hB hJ hr hε hε' ht p
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨meas,tail,rare,freq⟩ := reader_probability clocks supplied hρ hd hde
  exact ⟨reader S.B E,support S.B E,meas,tail,rare,freq,
    fun D _ => support_ae clocks supplied D,(h ρ hρ hρ').paths hd e⟩

end TetrominoDeposition.Shells.Variables
