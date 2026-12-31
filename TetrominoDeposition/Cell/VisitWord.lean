/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.MoveWords
public import TetrominoDeposition.Cell.PreviousArrival

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

/-- Read the word at decreasing, possibly nonconsecutive arrivals. -/
def visitWord (n : Counts) (s : Time) : List ℤ → ℤ → Set Time → Prop
  | [], _, _ => True
  | c :: cs, y, w => ∃ r ∈ w, ring n y r ∧ visitWord n s cs (y+c) (Ioo s r)

lemma visit_mono (h : visitWord n s cs y w) (hw : w ⊆ w') : visitWord n s cs y w' := by
  cases cs with
  | nil => trivial
  | cons c cs =>
    obtain ⟨u,hu,he⟩ := h
    exact ⟨u,hw hu,he⟩

lemma visit_prefix (h : visitWord n s cs y w) (k : ℕ) : visitWord n s (cs.take k) y w := by
  induction cs generalizing y w k with
  | nil => simp [visitWord]
  | cons c cs ih =>
    cases k with
    | zero => simp [visitWord]
    | succ k =>
      obtain ⟨u,hu,hr,ht⟩ := h
      exact ⟨u,hu,hr,ih ht k⟩

lemma visit_cut (h : visitWord n s cs y (Ioo s t)) (hst : s < t) :
    ∃ q : TrialCut s t, visitWord n s cs y (Ioc s (trialTime q)) := by
  cases cs with
  | nil =>
    obtain ⟨q,hq⟩ := trialTime_between hst
    exact ⟨⟨q,hq⟩,trivial⟩
  | cons c cs =>
    obtain ⟨u,hu,he⟩ := h
    obtain ⟨q,hq⟩ := trialTime_between hu.2
    exact ⟨⟨q,hu.1.trans hq.1,hq.2⟩,u,⟨hu.1,hq.1.le⟩,he⟩

def tracedSites : List ℤ → ℤ → ℕ → ℤ
  | [], y, _ => y
  | _ :: _, y, 0 => y
  | c :: cs, y, k+1 => tracedSites cs (y+c) k

lemma traced_zero (cs : List ℤ) (y : ℤ) :
    tracedSites (cs ++ [0]) y = tracedSites cs y := by
  induction cs generalizing y with
  | nil => funext j; cases j <;> simp [tracedSites]
  | cons c cs ih =>
    funext j
    cases j with
    | zero => rfl
    | succ k => exact congrFun (ih (y+c)) k

end TetrominoDeposition.Cell
