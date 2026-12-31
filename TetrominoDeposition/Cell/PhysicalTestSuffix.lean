/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestScores
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma realized {r t : Time} (hr : r ≤ t) {x y q : ℤ} {ω : Ω}
    (hn : good (X.N ω))
    (hq : q ∈ weightsAt (X.N ω) (marks (X.B ω)) r t x y) :
    ∃ k : ℤ, q ≤ k ∧
      X.HasScore (duration X t - duration X (t-r)) (duration X (t-r)) 0 x y ω
        (X.d * k - X.drift * duration X (t-r)) := by
  have hne : passage (X.N ω) (marks (X.B ω)) r t x y ≠ ⊥ :=
    mt passage_bot.mp (Set.ne_empty_iff_nonempty.mpr ⟨q,hq⟩)
  obtain ⟨k,hk,_⟩ := optimal_weight hn hr hne
  refine ⟨k,((passage_coe hn hr).mp hk).2 hq,k,?_,by simp⟩
  have hcut : duration X t - duration X (t-r) = duration X r := by
    unfold duration
    rw [NNReal.coe_sub hr]
    ring
  have hp := duration_le X (show t-r ≤ t from tsub_le_self)
  rw [X.slab_start, X.slab_finish (sub_nonneg.mpr hp) (duration_nonneg X _),
    sub_add_cancel, hcut, physical_duration, physical_duration]
  exact hk

lemma suffix_scale {r t : Time} (hr : r ≤ t) (k : ℤ) (h : ℝ) (x y : ℤ) :
    (X.d * k - X.drift * duration X (t-r)) - duration X (t-r)*X.speed 0 +
      (X.d*h/2) * |(x:ℝ) - y - 0 * duration X (t-r)| =
    X.d * ((k:ℝ) - ((t:ℝ)-r)*speedV X 0 + (h/2)*|(x:ℝ)-y|) := by
  rw [sub_sub, center, NNReal.coe_sub hr, zero_mul, sub_zero]
  ring

end PhysicalTest

end TetrominoDeposition.Cell
