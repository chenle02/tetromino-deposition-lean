/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.CellTiltTarget
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Cell.VelocityClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma incoming_eq (n : Counts) (m : Marks) (z : ℤ) (w : Window) (u : ℝ) :
    pay .output u '' choices n m z w .output = incomingValues n m w.val.1 w.val.2 z u := by
  ext v
  constructor
  · rintro ⟨⟨i,q⟩,hp,rfl⟩
    refine ⟨z+i,q,hp,?_⟩
    simp [pay,EndFixed.start,EndFixed.finish]
  · rintro ⟨x,q,hp,rfl⟩
    refine ⟨(x-z,q),?_,?_⟩
    · simpa [choices,EndFixed.start,EndFixed.finish] using hp
    · simp [pay,EndFixed.start,EndFixed.finish]

lemma affine_height {n : Counts} (hn : good n) (m : Marks) (t : Time) (z : ℤ) (u : ℝ) :
    flow realStep n m 0 (fun x => u * (x:ℝ)) t z - u * z =
      lineScore n m z (initialWindow t) .output u := by
  rw [lineScore,incoming_eq]
  exact (tilted_incoming (s:=0) (t:=t) (b:=m) (y:=z) hn bot_le u).csSup_eq.symm

theorem tilt_identity : TiltIdentity :=
  ⟨flow realStep,real_flow_causal,fun _ hn b =>
    ⟨flow_evolves reads_real hn b,affine_height hn b⟩⟩

end TetrominoDeposition.Cell
