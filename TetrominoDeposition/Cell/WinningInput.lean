/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningEdge
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

lemma possible_marks (h : MarkedClocks α P N B) (hr : Priorities β P N B R) :
    ∀ᵐ ω ∂P, allowedMarks α β (parentRecord N B R ω) := by
  have h₁ : ∀ᵐ ω ∂P, α = 1 → ∀ i, B ω i = true := by
    by_cases he : α = 1
    · exact ((endpoints h).2 he).mono fun _ hw _ => hw
    exact Eventually.of_forall fun _ hf => (he hf).elim
  have h₂ : ∀ᵐ ω ∂P, β = 0 → ∀ i, R ω i = false := by
    by_cases he : β = 0
    · exact (priority_zero hr he).mono fun _ hw _ => hw
    exact Eventually.of_forall fun _ hf => (he hf).elim
  exact h₁.and h₂

def repeatAgainst (H : Ω → ParentHistory) (O : ParentHistory) (z : Ω × Bits) : RepeatInput :=
  ((O,H z.1),z.2)

lemma repeatAgainst_meas {H : Ω → ParentHistory} (mh : Measurable H) (O : ParentHistory) :
    Measurable (repeatAgainst H O) :=
  (measurable_const.prodMk (mh.comp measurable_fst)).prodMk measurable_snd

def winTerm (H : Ω → ParentHistory) (O : ParentHistory)
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) (z : Ω × Bits) :=
  eventUnit (repeatAgainst H O z ∈ winningEdge u r T b m Λ i)

lemma winTerm_set {H : Ω → ParentHistory} (mh : Measurable H) (O : ParentHistory)
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet {z | repeatAgainst H O z ∈ winningEdge u r T b m Λ i} :=
  (winningEdge_meas u r T b m Λ i).preimage (repeatAgainst_meas mh O)

lemma winTerm_int {H : Ω → ParentHistory} (mh : Measurable H) (O : ParentHistory)
    (δ : unitInterval) (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    Integrable (winTerm H O u r T b m Λ i) (P.prod (coinLaw δ)) :=
  eventUnit_int (winTerm_set mh O u r T b m Λ i)

end TetrominoDeposition.Cell
