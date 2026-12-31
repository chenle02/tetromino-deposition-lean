/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FullPrice
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma score_int (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u : ℝ) :
    Integrable (scoreFromZero N (marks ∘ M) .output u y t) P :=
  (lineScore_mean (cell_inputs h) y (initialWindow t) .output u).1

lemma full_int (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ) :
    Integrable (fun ω => fullPrice y u b t (N ω) (M ω)) P :=
  (score_int h t 0 u).sup ((score_int h t y u).add (integrable_const b))

lemma diff_mean (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u : ℝ) :
    Integrable (diffScore N M t y u) P ∧ (∫ ω, diffScore N M t y u ω ∂P) = 0 := by
  refine ⟨(score_int h t 0 u).sub (score_int h t y u),?_⟩
  unfold diffScore
  rw [integral_sub (score_int h t 0 u) (score_int h t y u),
    (same_score (cell_inputs h) .output u t y).integral_eq,sub_self]

lemma hinge_zero (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u : ℝ) :
    2 * hinge P N M t y u 0 = ∫ ω, |diffScore N M t y u ω| ∂P := by
  obtain ⟨hi,he⟩ := diff_mean h t y u
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hi,he,sub_zero]
  simp only [hinge,sub_zero,PosPart.posPart]

lemma max_price (x y b : ℝ) : max x (y+b) = y+b+max (x-y-b) 0 := by
  by_cases h : x ≤ y+b
  · rw [max_eq_right h,max_eq_right (show x-y-b ≤ 0 by linarith),add_zero]
  · rw [max_eq_left (le_of_not_ge h),max_eq_left (show 0 ≤ x-y-b by linarith)]
    ring

lemma mean_price (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ) :
    (∫ ω, fullPrice y u b t (N ω) (M ω) ∂P) =
      (∫ ω, scoreFromZero N (marks ∘ M) .output u 0 t ω ∂P) + b + hinge P N M t y u b := by
  let Y := scoreFromZero N (marks ∘ M) .output u y t
  let X := diffScore N M t y u
  have he (ω : Ω) : fullPrice y u b t (N ω) (M ω) = Y ω+b+max (X ω-b) 0 :=
    max_price _ _ _
  have hi : Integrable (fun ω => Y ω+b) P := (score_int h t y u).add (integrable_const b)
  have hj : Integrable (fun ω => max (X ω-b) 0) P :=
    ((diff_mean h t y u).1.sub (integrable_const b)).pos_part
  simp_rw [he]
  rw [integral_add hi hj,integral_add (score_int h t y u) (integrable_const b),
    (same_score (cell_inputs h) .output u t y).integral_eq,integral_const,
    probReal_univ,one_smul]
  rfl

end Competition

end TetrominoDeposition.Cell
