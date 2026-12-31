/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningMean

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

lemma win_ordinary (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : 0 < α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * ((T:ℝ)-r))
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    let H := parentRecord N B R
    3/4 * (∫ ω, fitTotal u r T m Λ (H ω) ∂P) ≤
      Real.exp (-((T:ℝ)-(r:ℝ))/2) +
      ∫ z, winningTotal u r T b m Λ (repeatCandidate H z) ∂P.prod (fieldLaw δ) := by
  intro H
  have hh := (repeat_distribution h hr δ).comp (winningTotal_meas u r T b m Λ)
  exact (win_average h hr ha hβ hrt hb hs u m Λ).trans_eq
    (congrArg (fun x => Real.exp (-((T:ℝ)-(r:ℝ))/2) + x) hh.integral_eq.symm)

lemma win_integrable (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    Integrable (fun z => winningTotal u r T b m Λ
      (repeatCandidate (parentRecord N B R) z)) (P.prod (fieldLaw δ)) :=
  winningTotal_int (proposalLaw α β δ Ω P N B R h hr).measurable _ _ _ _ _ _

end TetrominoDeposition.Cell
