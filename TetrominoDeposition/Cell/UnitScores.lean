/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.FirstSharedTarget
public import TetrominoDeposition.Cell.CompetitionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Y V : Pair} {Z : Board} {p : Race} {h : Profile ℝ}
  {i j k y : ℤ} {e : Bool} {x r s a δ : ℝ} {w : List Launch}

def onGrid (a : ℝ) (v : Value) : Prop :=
  v = ⊥ ∨ ∃ m : ℤ, v = ((a+m:ℝ):Value)

lemma grid_one {s' : Value} (hv : onGrid a s') : onGrid a (s'+1) := by
  rcases hv with rfl|⟨m,rfl⟩
  · simp [onGrid]
  · refine Or.inr ⟨m+1,?_⟩
    rw [Int.cast_add,Int.cast_one,← add_assoc,WithBot.coe_add (a+(m:ℝ)) 1,WithBot.coe_one]

lemma grid_spread (g : ∀ j, onGrid a (Z j)) (i : ℤ) (e : Bool) (j : ℤ) :
    onGrid a (spread Z i e j) := by
  unfold spread
  split
  · exact grid_one (g i)
  split
  · rcases max_choice (Z j) (Z i) with h|h
    · rw [h]; exact g j
    · rw [h]; exact g i
  exact g j

lemma grid_prefix (y : ℤ) (a : ℝ) (w : List Launch) :
    ∀ j, onGrid a ((w.foldl send (beginRace y a)).original.right j) := by
  have hi (j : ℤ) : onGrid a ((beginRace y a).original.right j) := by
    simp only [beginRace,start]
    split
    · exact Or.inr ⟨0,by simp⟩
    · exact Or.inl rfl
  suffices ∀ p : Race, (∀ j, onGrid a (p.original.right j)) →
      ∀ j, onGrid a ((w.foldl send p).original.right j) from this _ hi
  induction w with
  | nil => exact fun _ h => h
  | cons z w ih =>
    intro p hp
    apply ih (send p z)
    rcases z with ⟨_|i,e⟩
    · exact hp
    · exact grid_spread hp i e

lemma grid_gap {v : Value} (hv : onGrid a v) (hw : onGrid a ((s+δ:ℝ):Value))
    (hd : δ < 1) (hlt : v < ((s+δ:ℝ):Value)) : v < (s:Value) := by
  rcases hv with rfl|⟨m,rfl⟩
  · simp
  rcases hw with he|⟨n,he⟩
  · simp at he
  have h := WithBot.coe_inj.mp he
  have hmn : m < n := by
    rw [he,WithBot.coe_lt_coe,add_lt_add_iff_left] at hlt
    exact_mod_cast hlt
  rw [WithBot.coe_lt_coe]
  have h1 : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
  linarith

end Competition

end TetrominoDeposition.Cell
