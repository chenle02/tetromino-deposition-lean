/-
Le Chen. The same tagged list traces the same sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PanelShift.Layers

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PanelShift

open Cell (AxisZ)
open Diameter (panel)

def entry (r : ℝ) (d : Decision) : Decision := ⟨slide r d.post,d.tag,d.move⟩

def carry (r : ℝ) (p : History) : History :=
  ⟨slide r p.first,slide r p.last,p.start,p.steps.map (entry r)⟩

lemma carry_word (r : ℝ) (p : History) : (carry r p).word = p.word := by
  simp only [History.word,carry,List.map_map]
  rfl

lemma carry_reward (r : ℝ) (p : History) : (carry r p).reward = p.reward := by
  simp only [History.reward,carry,List.map_map]
  rfl

lemma carry_prefix (r : ℝ) (x : Layer) (l : List Decision) :
    ((l.map (entry r)).takeWhile fun d => decide (d.post ≤ slide r x)).length =
      (l.takeWhile fun d => decide (d.post ≤ x)).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have he : (entry r d).post ≤ slide r x ↔ d.post ≤ x := slide_le
    simp only [List.map_cons,List.takeWhile_cons,he]
    split <;> simp [ih]

lemma carry_site (r : ℝ) (p : History) (x : Layer) :
    (carry r p).site (slide r x) = p.site x := by
  rw [History.site,carry_word,History.site]
  exact congrArg (Cell.tracedSites p.word p.start) (carry_prefix r x p.steps)

lemma carry_ordered (r : ℝ) {p : History}
    (h : p.steps.Pairwise (fun d e => d.post < e.post)) :
    (carry r p).steps.Pairwise (fun d e => d.post < e.post) :=
  h.map (entry r) (fun _ _ he => slide_strict r he)

lemma carry_duration (r : ℝ) (p : History) : (carry r p).duration = p.duration := by
  change time p.last + r - (time p.first + r) = time p.last - time p.first
  exact add_sub_add_right_eq_sub _ _ _

end TetrominoDeposition.Shells.PanelShift
