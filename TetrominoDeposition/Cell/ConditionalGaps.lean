/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.TicketFactor
public import TetrominoDeposition.Cell.GapPoisson

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

lemma gapOrder.laplace (g : gapOrder O r T l)
    (h : allowedMarks α β O) (hb : β = 0 ∨ (β:ℝ) = 1/2) (δ : unitInterval) (hn : regular n) :
    (∫ m : ThreeMarks, Real.exp (-(repeats O (withMarks n m) m.2 r T l : ℝ))
      ∂threeLaw α β δ) ≤ gapFactor α δ ^ gapCount O r T l n := by
  simp_rw [g.product hn]
  rw [ticket_integral _ _ _ _ _ (g.injective hn),← g.ticket_count hn,← Finset.prod_const]
  apply Finset.prod_le_prod₀ _ (fun q _ => TetrominoDeposition.Cell.ticket_bound h hb δ q)
  intro q _
  apply integral_nonneg
  intro m
  simp only [Pi.zero_apply,ticketFactor,matchFactor]
  split
  · exact (Real.exp_pos _).le
  · exact zero_le_one

lemma gap_generating (s : Time) (q : ℝ) :
    (∫ j, q^j ∂poissonMeasure s) = Real.exp ((s:ℝ)*(q-1)) := by
  rw [integral_poissonMeasure]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((s:ℝ)*q)).mul_left (Real.exp (-(s:ℝ)))
  refine HasSum.tsum_eq ?_
  convert h using 1
  · funext j
    rw [smul_eq_mul,mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ,← Real.exp_add]
    congr 1
    ring

lemma gapOrder.expectation (g : gapOrder O r T l) (h : MarkedClocks α P N B) (q : ℝ) :
    (∫ ω, q ^ gapCount O r T l (N ω) ∂P) =
      Real.exp (((lastVisit O r T l - r : Time) : ℝ)*(q-1)) :=
  ((g.poisson h).integral_comp (measurable_of_countable
    (fun j : ℕ => q^j)).aestronglyMeasurable).trans (gap_generating _ _)

end TetrominoDeposition.Cell
