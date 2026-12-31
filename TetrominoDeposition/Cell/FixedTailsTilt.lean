/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.AgeDifference
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

variable {n : Counts} {m : Marks} {y : ℤ} {s : Time} {u : ℝ}

/-- The winning tilted value is attained by a realized reward. -/
lemma attain (hn : good n) (w : Window) (y : ℤ) (u : ℝ) :
    ∃ x q : ℤ, q ∈ weightsAt n m w.val.1 w.val.2 x y ∧
      lineScore n m y w .output u = (q:ℝ) + u * ((x:ℝ) - y) := by
  rw [lineScore,incoming_eq]
  have hg := tilted_incoming (b:=m) (s:=w.val.1) (t:=w.val.2) (y:=y) hn w.property u
  rw [hg.csSup_eq]
  obtain ⟨x,q,hq,he⟩ := hg.1
  exact ⟨x,q,((passage_coe hn w.property).mp hq).1,he⟩

/-- Test any maximizing flat path, without a tie rule. -/
lemma route_le (hn : good n) {p : Trail} (hp : p ∈ routes n m 0 s y) (u : ℝ) :
    (p.2.2:ℝ) + u * ((p.2.1:ℝ) - y) ≤ lineScore n m y (initialWindow s) .output u := by
  have h : u * (p.2.1:ℝ) + (p.2.2:ℝ) ≤
      flow realStep n m 0 (fun x => u * (x:ℝ)) s y :=
    (profile_max hn (fun x => u * (x:ℝ))).2 ⟨p,hp,rfl⟩
  rw [← affine_height hn]
  linarith only [h]

lemma flat_attain (hn : good n) (b : Bits) (s : Time) (y : ℤ) :
    ∃ p ∈ routes n (marks b) 0 s y, (p.2.2:ℝ) = height n b s y 0 := by
  obtain ⟨p,hp,he⟩ := (profile_max (s:=0) (t:=s) (y:=y) (b:=marks b) hn 0).1
  change (0:ℝ) + (p.2.2:ℝ) = _ at he
  exact ⟨p,hp,(zero_add _).symm.trans he⟩

end FixedTails

end TetrominoDeposition.Cell
