/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceGainClosure
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.PriceMomentsTarget
public import Mathlib.Probability.Moments.IntegrableExpMul

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {y : ℤ} {t : Time} {B : Bits} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma integer_score (hn : good n) (he : exactDepth n) (B : Bits) (t : Time) (y : ℤ) :
    ∃ a : ℤ, lineScore n (marks B) y (initialWindow t) .output 0 = a := by
  obtain ⟨⟨i,a⟩,_,ha⟩ := (score_is_max (b:=marks B) (z:=y) (w:=initialWindow t)
    (side:=.output) (u:=0) hn he).1
  exact ⟨a,by simpa [pay] using ha.symm⟩

lemma integer_diff (h : MarkedClocks α P N M) (t : Time) (y : ℤ) :
    ∀ᵐ ω ∂P, ∃ a : ℤ, diffScore N M t y 0 ω = (a:ℝ) := by
  filter_upwards [search_event h.1] with ω hw
  obtain ⟨i,hi⟩ := integer_score hw.1 hw.2 (M ω) t 0
  obtain ⟨j,hj⟩ := integer_score hw.1 hw.2 (M ω) t y
  refine ⟨i-j,?_⟩
  simp only [diffScore,scoreFromZero,comp_apply,hi,hj,Int.cast_sub]

lemma diff_exp (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * diffScore N M t y 0 ω)) P := by
  have hi := (score_exp_int (cell_inputs h) .output 0 0 t θ).add
    (score_exp_int (cell_inputs h) .output 0 y t (-θ))
  refine hi.mono' (Real.measurable_exp.comp_aemeasurable
    (aemeasurable_const.mul (diff_mean h t y 0).1.aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [search_event h.1] with ω hw
  let F := fun i => scoreFromZero N (marks ∘ M) .output 0 i t ω
  have hf i : 0 ≤ F i := lineScore_nonneg hw.1 hw.2
  change ‖Real.exp (θ * (F 0 - F y))‖ ≤ Real.exp (θ * F 0) + Real.exp (-θ * F y)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 θ with hθ|hθ
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_self _ (hf y)) hθ)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (by linarith [mul_nonpos_of_nonpos_of_nonneg hθ (hf 0)]))

lemma diff_power (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (k : ℕ) :
    Integrable (fun ω => diffScore N M t y 0 ω ^ k) P :=
  integrable_pow_of_integrable_exp_mul one_ne_zero (diff_exp h t y 1) (diff_exp h t y (-1)) k

end Competition

end TetrominoDeposition.Cell
