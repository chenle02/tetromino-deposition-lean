/-
Le Chen. Shift the initial site and every encountered tag. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SpatialLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

def shiftDecision (d : ℤ) (u : Decision) : Decision :=
  ⟨u.post,u.tag.map (fun z => (z.1-d,z.2)),u.move⟩

def shiftPath (d : ℤ) (p : History) : History :=
  ⟨p.first,p.last,p.start-d,p.steps.map (shiftDecision d)⟩

lemma shift_allowed (d : ℤ) (u : Decision) :
    (shiftDecision d u).Allowed ↔ u.Allowed := by
  cases u with
  | mk post tag move => cases tag <;> rfl

lemma shift_reward (d : ℤ) (p : History) : (shiftPath d p).reward = p.reward := by
  have he : Decision.reward ∘ shiftDecision d = Decision.reward := by
    funext u
    cases u with
    | mk post tag move => cases tag <;> rfl
  simp only [History.reward,shiftPath,List.map_map,he]

lemma shift_word (d : ℤ) (p : History) : (shiftPath d p).word = p.word := by
  simp only [History.word,shiftPath,List.map_map]
  rfl

lemma shift_undo (p : History) (d : ℤ) : shiftPath (-d) (shiftPath d p) = p := by
  have he : shiftDecision (-d) ∘ shiftDecision d = id := by
    funext u
    cases u with
    | mk post tag move => cases tag <;> simp [shiftDecision]
  simp [shiftPath,List.map_map,he]

private lemma trace_shift (d i : ℤ) (l : List ℤ) (k : ℕ) :
    Cell.tracedSites l (i-d) k = Cell.tracedSites l i k - d := by
  induction l generalizing i k with
  | nil => rfl
  | cons c l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Cell.tracedSites,Cell.tracedSites,show i-d+c = i+c-d by omega,ih]

lemma shift_site (d : ℤ) (p : History) (c : Layer) :
    (shiftPath d p).site c = p.site c - d := by
  have hm (l : List Decision) :
      ((l.map (shiftDecision d)).takeWhile (fun u => decide (u.post ≤ c))).length =
      (l.takeWhile (fun u => decide (u.post ≤ c))).length := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      by_cases h : u.post ≤ c
      · have hu : (shiftDecision d u).post ≤ c := h
        simp [h,hu,ih]
      · have hu : ¬ (shiftDecision d u).post ≤ c := h
        simp [h,hu]
  rw [History.site,shift_word]
  exact (congrArg (Cell.tracedSites p.word (p.start-d)) (hm p.steps)).trans (trace_shift _ _ _ _)

lemma shift_finish (d : ℤ) (p : History) :
    (shiftPath d p).finish = p.finish - d := shift_site d p p.last

end TetrominoDeposition.Shells.Interior
