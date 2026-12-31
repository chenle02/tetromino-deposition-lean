/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.QuartileTests
public import TetrominoDeposition.Cell.SimultaneousPay
public import TetrominoDeposition.Cell.PieceDeviation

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

open scoped Classical

def failedPiece (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (l : Time)
    (a X h w : ℝ) (y : ℤ) :=
  ⋃ p ∈ pieceTilts v a l X h w, excessSet N M v l y h p

omit [MeasurableSpace Ω] in
lemma piece_bracket (v : ℝ → ℝ) (l : Time) (a X h w : ℝ) (y : ℤ)
    {ω : Ω} (hω : ω ∉ failedPiece N M v l a X h w y)
    (hp : p ∈ pieceTilts v a l X h w) :
    let f := laterValue (N ω) (marks (M ω)) (remainingPart l) (takenPart l) y p
    share*l*v p-share*h ≤ f ∧ f ≤ share*l*v p+share*h := by
  have hn : ω ∉ excessSet N M v l y h p :=
    fun h' => hω (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,h'⟩⟩)
  unfold excessSet at hn
  simp only [mem_ofPred_eq,not_lt,abs_le] at hn
  dsimp only
  constructor <;> linarith

lemma tested_pay (hn : good n) (hd : exactDepth n) (b : Marks)
    (v : ℝ → ℝ) (l : Time) (a X h w : ℝ) (y : ℤ)
    (ht : ∀ p ∈ pieceTilts v a l X h w,
      let f := laterValue n b (remainingPart l) (takenPart l) y p
      share*l*v p-share*h ≤ f ∧ f ≤ share*l*v p+share*h) :
    let m := centreTest v a l X h
    let z := y+(observe .output m (takenPart l) y
      (readScores (resumeAt (remainingPart l) (n,b)))).2
    ∃ k ∈ weightsAt n b (remainingPart l) l z y,
      fourTests v a l X h w k ((z:ℝ)-y) := by
  intro m z
  let r := testRadius v a l X h
  obtain ⟨k,hk,h₁,h₂⟩ := chosen_weight hn hd b (remainingPart l) (takenPart l) y m
  rw [split_piece] at hk
  exact ⟨k,hk,(ht m (by simp [pieceTilts,m])).1.trans_eq h₁.symm,
    (h₂ _).trans (ht (m-r) (by simp [pieceTilts,m,r])).2,
    (h₂ _).trans (ht (m+r) (by simp [pieceTilts,m,r])).2,
    (h₂ _).trans (ht w (by simp [pieceTilts])).2⟩

end Chord

end TetrominoDeposition.Cell
