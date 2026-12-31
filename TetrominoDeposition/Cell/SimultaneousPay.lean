/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.IncomingChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

lemma chosen_weight (hn : good n) (hd : exactDepth n) (b : Marks)
    (u d : Time) (y : ℤ) (p : ℝ) :
    let z := y+(observe .output p d y (readScores (resumeAt u (n,b)))).2
    ∃ k ∈ weightsAt n b u (u+d) z y,
      (k:ℝ) + p*((z:ℝ)-y) = laterValue n b u d y p ∧
      ∀ w : ℝ, (k:ℝ)+w*((z:ℝ)-y) ≤ laterValue n b u d y w := by
  simp only [future_read hn hd,laterValue,observe,laterScores,move_initial]
  let W := spanWindow u d
  let i := (scores n b y W .output p).2
  obtain ⟨k,hk,hp⟩ := (least_winner (b:=b) (w:=W) (z:=y) (side:=.output) (u:=p) hn hd).1
  have h₁ : passage n b u (u+d) (y+i) y = ↑k := hk
  refine ⟨k,((passage_coe hn le_self_add).mp h₁).1,?_,?_⟩
  · simpa [pay,EndFixed.start,EndFixed.finish,i,W,scores] using hp
  intro w
  have h₂ := (score_is_max (b:=b) (w:=W) (z:=y) (side:=.output) (u:=w) hn hd).2
    (mem_image_of_mem _ hk)
  simpa [pay,EndFixed.start,EndFixed.finish,i,W,scores] using h₂

end Chord

end TetrominoDeposition.Cell
