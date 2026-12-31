/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceAdvance
public import TetrominoDeposition.Cell.TiltDeviationCost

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

def carryFailure (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ)
    (a w e E : ℝ) (s t l : Time) (x y : ℤ) :=
  failedAt N M t l (atBudget v a w e E s x t) (remainingValue v a e s x t) y
    (remainingValue v a e s x l y)

lemma piece_extension (hc : MarkedClocks α P N M) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H)
    (hq : 8 ≤ q) (hk : H.K ∈ usable P N M H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hl : 1000 ≤ (l:ℝ)) (hs : l ≤ s) (ht : t ≤ remainingPart l)
    (hd : 0 ≤ D) (x : ℤ) :
    let v := velocity P N (marks ∘ M)
    let A := atBudget v a w e E s x
    let F := fun u z => carryFailure N M v a w e E s t u x z
    (∀ z, A (remainingPart l) z → P.real (F (remainingPart l) z) ≤ D) →
    ∀ y, A l y → P.real (F l y) ≤
      4*(pieceBound H v a w s e E*((l:ℝ)/s)^(piecePower H))^q+D := by
  intro v A F hf y hy
  let m := centreTest v a l ((x:ℝ)-y) (pieceTolerance s e l)
  obtain ⟨hi,hm⟩ := selection_fresh hc (remainingPart l) (takenPart l) y m
  have hb := piece_bad_probability hc hH hr hp hq hk hw he hE hl hs ((x:ℝ)-y) y hy
  have hu : remainingPart l ≤ l := le_self_add.trans_eq (split_piece l)
  exact extend_delivery hc ht hu (G:=A (remainingPart l)) (U:=remainingValue v a e s x
    (remainingPart l)) (V:=remainingValue v a e s x t) hi hm hd hf hb
    (advance_ae hc (cell_convex hc) hw he hE (by linarith) hs hy)

end Chord

end TetrominoDeposition.Cell
