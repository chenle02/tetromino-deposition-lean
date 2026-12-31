/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.TicketLaw
public import TetrominoDeposition.Cell.TicketProduct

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

def gapFactor (α δ : unitInterval) := 1 - 1/2 * matchRate α * (δ:ℝ)

lemma exp_minus_one : Real.exp (-1) ≤ 1/2 := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

lemma gapFactor_bounds (ha : 0 < α) (δ : unitInterval) :
    gapFactor α δ ∈ Icc (0:ℝ) 1 := by
  have h₁ := (rate_pos ha).le
  have h₂ := rate_le α
  have h₃ := δ.2.1
  have h₄ := δ.2.2
  unfold gapFactor
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₄ h₁]

lemma ticket_bound (h : allowedMarks α β O) (hb : β = 0 ∨ (β:ℝ) = 1/2)
    (δ : unitInterval) (q : Ticket) :
    (∫ m, ticketFactor O q (markTriple q.1 m) ∂threeLaw α β δ) ≤ gapFactor α δ := by
  have e := (triple_law α β δ q.1).hasLaw.integral_comp
    (measurable_of_countable (ticketFactor O q)).aestronglyMeasurable
  refine e.trans_le ?_
  rw [ticketFactor,triple_integral,gapFactor]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ δ.2.1
  exact mul_le_mul (by linarith [exp_minus_one]) (h.bound hb _)
    (by
      unfold matchRate
      split
      · norm_num
      · exact div_nonneg (le_min α.2.1 (sub_nonneg.mpr α.2.2)) (by norm_num))
    (by linarith [exp_minus_one])

lemma ticket_integral (O : ParentHistory) (α β δ : unitInterval)
    (s : Finset Ticket) (hi : InjOn Prod.fst (s : Set Ticket)) :
    (∫ m, ∏ q ∈ s, ticketFactor O q (markTriple q.1 m) ∂threeLaw α β δ) =
      ∏ q ∈ s, ∫ m, ticketFactor O q (markTriple q.1 m) ∂threeLaw α β δ := by
  have hi' : Injective (fun q : s => q.val.1) :=
    fun a b he => Subtype.ext (hi a.property b.property he)
  have e := ((markTriple_independent α β δ).precomp hi').integral_fun_prod_comp
    (f:=fun q : s => ticketFactor O q.val) (fun _ => (markTriple_meas _).aemeasurable)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)
  rw [← Finset.prod_coe_sort]
  refine Eq.trans (b := ∫ m, ∏ q : s, ticketFactor O q.val (markTriple q.val.1 m)
    ∂threeLaw α β δ) ?_ e
  apply integral_congr_ae
  filter_upwards with m
  exact (Finset.prod_coe_sort (f := fun q : Ticket => ticketFactor O q (markTriple q.1 m))
    (s := s)).symm

end TetrominoDeposition.Cell
