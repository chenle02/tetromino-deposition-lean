/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsTilt
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

/-- Joint event on the score field, with either sign of the half-tilt. -/
def high (s : Time) (y : ℤ) (h r : ℝ) : Set ScoreField :=
  {X | r < (X y (initialWindow s) .output (h/2)).1 ∨
    r < (X y (initialWindow s) .output (-(h/2))).1}

lemma high_meas (s : Time) (y : ℤ) (h r : ℝ) : MeasurableSet (high s y h r) :=
  (measurableSet_lt measurable_const (observe_meas .output (h/2) s y).fst).union
    (measurableSet_lt measurable_const (observe_meas .output (-(h/2)) s y).fst)

lemma high_of_route {n : Counts} {b : Bits} {p : Trail} {s : Time} {y : ℤ} {h r : ℝ}
    (hn : good n) (hp : p ∈ routes n (marks b) 0 s y)
    (hr : r < (p.2.2:ℝ) + h/2 * distance p.2.1 y) :
    scores n (marks b) ∈ high s y h r := by
  unfold distance at hr
  rcases le_total 0 ((p.2.1:ℝ) - y) with hx|hx
  · rw [abs_of_nonneg hx] at hr
    exact .inl (hr.trans_le (route_le hn hp _))
  · rw [abs_of_nonpos hx,mul_neg,← neg_mul] at hr
    exact .inr (hr.trans_le (route_le hn hp _))

lemma high_to_excess {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {ω : Ω}
    (hn : good (N ω)) (a s : Time) (y : ℤ) (v K z : ℝ) {h : ℝ} (hh : 0 < h)
    (he : laterScores a (scores (N ω) (marks (M ω))) ∈ high s y h (z*K + (s:ℝ)*v)) :
    ω ∈ testExcess N M v (a+s) h K z y y := by
  have aux (u : ℝ) (hu : |u| = h/2)
      (hu' : z*K + (s:ℝ)*v < lineScore (N ω) (marks (M ω)) y
        (moveWindow a (initialWindow s)) .output u) :
      ω ∈ testExcess N M v (a+s) h K z y y := by
    obtain ⟨x,q,hq,heq⟩ := attain (m:=marks (M ω)) hn (moveWindow a (initialWindow s)) y u
    rw [heq] at hu'
    change q ∈ weightsAt (N ω) (marks (M ω)) (a+0) (a+s) x y at hq
    rw [add_zero] at hq
    refine ⟨a,le_self_add,y,⟨le_rfl,le_rfl⟩,x,q,hq,?_⟩
    have hx := le_abs_self (u * ((x:ℝ) - y))
    rw [abs_mul,hu] at hx
    rw [NNReal.coe_add]
    linarith only [hu',hx]
  rcases he with he|he
  · exact aux _ (abs_of_pos (half_pos hh)) he
  · exact aux (-(h/2)) (by rw [abs_neg,abs_of_pos (half_pos hh)]) he

end FixedTails

end TetrominoDeposition.Cell
