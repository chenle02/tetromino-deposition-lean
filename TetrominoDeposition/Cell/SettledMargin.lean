/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.SafePayment
public import TetrominoDeposition.Cell.TurnBudget
public import TetrominoDeposition.Cell.SharedInputClosure
public import TetrominoDeposition.Cell.IncomingTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

lemma line_margin (hn : good n) (B : Bits) (T : Time) (hy : 1 ≤ y)
    (hu : 0 ≤ u) (hd : 0 < δ)
    (hx : sameInput n B T y u)
    (hp : let X := lineScore n (marks B) 0 (initialWindow T) .output u -
        lineScore n (marks B) y (initialWindow T) .output u
      0 ≤ b - X ∧ b - X ≤ 1 - δ ∧ (b - X = 0 → u = 0)) :
    ∀ᶠ q : ℕ in atTop, margin y u b δ (packet T q n B) ∧
      hasChange y u (keepOrdinary (packet T q n B)) := by
  filter_upwards [((sharedInput.{0}.1 n hn T y hy).2)] with q hq
  obtain ⟨h₀,h₁,_,he⟩ := hq B u
  refine ⟨?_,he.mp hx⟩
  dsimp only at hp
  rw [← affine_height hn,← affine_height hn] at hp
  have hA : suffixHeight u (packet T q n B) 0 = flow realStep n (marks B) 0
      (fun j => u*(j:ℝ)) T 0 := h₀
  have hB : suffixHeight u (packet T q n B) y = flow realStep n (marks B) 0
      (fun j => u*(j:ℝ)) T y := h₁
  rw [← hA,← hB,Int.cast_zero,mul_zero] at hp
  obtain ⟨ha,hb,hh⟩ := hp
  refine ⟨⟨hu,?_,?_,?_⟩,?_⟩
  · linarith
  · linarith
  · exact fun h => hh (by linarith)
  · let H := suffixHeight u (packet T q n B)
    change max (H 0) (H y - u*y+b) + δ ≤ H 0 + 1
    rw [max_eq_right (show H 0 ≤ H y - u*y+b by unfold H; linarith)]
    unfold H
    linarith

end Competition

end TetrominoDeposition.Cell
