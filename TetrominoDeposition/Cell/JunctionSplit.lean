/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionTarget
public import TetrominoDeposition.Cell.LegCut
public import TetrominoDeposition.Cell.LegBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

lemma exists_split (hn : good n) (hd : exactDepth n) (b : Marks) (u : ℝ) (d T : Time) :
    ∃ x p, optimalSplit n b u d T x p := by
  obtain ⟨x,f,p,hf,hp,he⟩ :=
    (winning_leg hn hd b (initialWindow (d+T)) 0 .output u).cut (s:=d) (t:=T) hn
  refine ⟨x,p,hp,le_antisymm (he.trans (add_le_add_left
    (hf.to_output (v:=initialWindow d) hn hd) p)) ?_⟩
  have hi := winning_leg hn hd b (initialWindow d) x .output u
  have hj := leg.join hn (bot_le : (0:Time) ≤ d) (le_self_add : d ≤ d+T) hi hp
  exact hj.to_output (v:=initialWindow (d+T)) hn hd

lemma last_score (hn : good n) (hd : exactDepth n) (hl : leg n b d (d+T) x 0 u p)
    (w : ℝ) :
    p + (w-u)*(x:ℝ) ≤ lineScore n b 0 (moveWindow d (initialWindow T)) .output w := by
  let V := moveWindow d (initialWindow T)
  have hx : leg n b V.val.1 V.val.2 x 0 w (p+(w-u)*(x:ℝ)) := by
    have h₀ : V.val.1 = d := add_zero _
    rw [h₀]
    obtain ⟨q,hq,rfl⟩ := hl
    exact ⟨q,hq,by push_cast; ring⟩
  exact hx.to_output (v:=V) hn hd

end Junction

end TetrominoDeposition.Cell
