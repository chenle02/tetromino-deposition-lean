/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.RepeatLaplace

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

lemma repeat_decay (ha : 0 < α) (δ : unitInterval) {a k b : ℝ}
    (hd : k/2 ≤ a) (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * k) :
    Real.exp (a * (gapFactor α δ-1)) ≤ Real.exp (-b) * (1/4) := by
  have hq : 0 ≤ (δ:ℝ) * matchRate α := mul_nonneg δ.2.1 (rate_pos ha).le
  have hc := mul_le_mul_of_nonneg_left hd hq
  have e : Real.exp (-3) ≤ 1/4 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 3])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,gapFactor]
  linarith

lemma gapOrder.tail (g : gapOrder O r T l) (ha : 0 < α)
    (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ho : allowedMarks α β O) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (δ : unitInterval)
    {k b : ℝ} (hd : k/2 ≤ (lastVisit O r T l : ℝ) - (r:ℝ))
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * k) :
    (P.prod (coinLaw δ)).real {p | (repeats O (parentRecord N B R p.1) p.2 r T l : ℝ) ≤ b}
      ≤ 1/4 := by
  have hi := repeatSample_int h hr δ O r T l
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi (Real.exp (-b))
  have he := g.laplace_bound ha h hr ho hβ δ
  rw [NNReal.coe_sub g.lower] at he
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-b))
  refine le_trans ?_ (hm.trans (he.trans (repeat_decay ha δ hd hb hs)))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact measureReal_mono fun _ hp => Real.exp_le_exp.mpr (neg_le_neg hp)

end TetrominoDeposition.Cell
