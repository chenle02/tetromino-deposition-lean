/-
Le Chen. T:sh-order, I13e–g. D1–D3 of L:sh-i13. Book, Chapter 20. Proof at the statement.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Assembly
public import TetrominoDeposition.Sh.UprightCrossings.Condition.Closure
public import TetrominoDeposition.Sh.UprightCrossings.Slab.Law
public import TetrominoDeposition.Sh.UprightCrossings.Unit
public import TetrominoDeposition.Cell.Bits
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh

open Shells Upright Upright.Crossing

/-- D1, D2 and D3 with the reader, clock laws and hypotheses of the target. The common constants
use only one reference clock law. -/
theorem uprightCrossings.{u} : UprightCrossings.{u} := by
  intro paths S g phys _ support slab force read hr ker d D δ H e η param
  obtain ⟨Ω,_,P,_,N,_,clocks⟩ := Cell.bits_exist.{u} 1
  have hN : Graphical.Clocks P N := clocks.1
  obtain ⟨hμ,hclock,hquiet⟩ := clock_supply hN
  have : IsProbabilityMeasure (Addition.pairLaw P N) := hμ
  obtain ⟨q,l,C,k,hq,hC,hk,hb⟩ := slab (1/8) (by constructor <;> norm_num)
  obtain ⟨an⟩ := analytic_of_support phys support hq hC hk
  have law := slab_law paths hN phys hb
  obtain ⟨R,unit⟩ := radius force
  obtain ⟨A,_,lev⟩ := levels (μ := Addition.pairLaw P N) hclock phys unit.1.le
    (unit_returns paths hN phys unit)
  have cond := condition hN hr ker
  obtain ⟨M,J,hM,hJ,hs⟩ := Panels.schedule (μ := Addition.pairLaw P N)
    (ν := Insertion.uniforms Unit) an law hquiet lev unit.1.le cond param
  exact Panels.assemble hN hr phys param an.c_pos hM unit hJ hs

end TetrominoDeposition.Sh
