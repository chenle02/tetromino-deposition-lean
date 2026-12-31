/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningUpper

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

variable {p : ParentHistory} {x : TrialField}

variable {η : ℝ}

lemma meeting_estimate (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : 0 < α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * ((T:ℝ)-r))
    (hη : P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} ≤ η) (m : ℕ) :
    let H := parentRecord N B R
    let k := (T:ℝ) - (r:ℝ)
    3/4 * P.real {ω | ancestor u r T (H ω) 0 ≠ ancestor u r T (H ω) m} ≤
      Real.exp (-k/2) + ((m:ℝ)*(96*(δ:ℝ)^2*k) + 5*η) := by
  intro H k
  have hg := (fitTotal_limit h hr u r T m).const_mul (3/4)
  apply le_of_tendsto hg
  exact Eventually.of_forall fun Λ =>
    (win_ordinary h hr ha hβ hrt hb hs u m Λ).trans
      (add_le_add_right (win_upper h hr hrt hη δ m Λ) _)

def meetingConstant (α : unitInterval) := 50000 / (matchRate α)^2

lemma meetingConstant_pos (ha : 0 < α) : 0 < meetingConstant α := by
  have := rate_pos ha
  unfold meetingConstant
  positivity

lemma meetingConstant_large (ha : 0 < α) : 50000 ≤ meetingConstant α := by
  rw [meetingConstant,le_div_iff₀ (pow_pos (rate_pos ha) 2)]
  nlinarith [sq_nonneg ((1:ℝ) - matchRate α),mul_nonneg (rate_pos ha).le
    (show 0 ≤ 1 - matchRate α by linarith [rate_le α])]

end TetrominoDeposition.Cell
