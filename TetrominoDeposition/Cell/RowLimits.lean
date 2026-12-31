/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripEnds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

abbrev RowMap := Catalogue × Catalogue → Catalogue

def rowLift {U : RowMap} (h : MeasurePreserving U (μ.prod μ) μ)
    (hx : MemLp X 2 μ) : Lp ℝ 2 (μ.prod μ) :=
  (hx.comp_measurePreserving h).toLp _

omit [IsProbabilityMeasure μ] in
lemma lift_dist {U : RowMap} (h : MeasurePreserving U (μ.prod μ) μ)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    dist (rowLift h hx) (rowLift h hy) = dist (hx.toLp X) (hy.toLp Y) :=
  (Lp.isometry_compMeasurePreserving h).dist_eq (hx.toLp X) (hy.toLp Y)

lemma lift_tends {U : ℕ → RowMap} {V : RowMap}
    (hu : ∀ n, MeasurePreserving (U n) (μ.prod μ) μ)
    (hv : MeasurePreserving V (μ.prod μ) μ)
    (h : ∀ (J : Finset ℤ) (Y : Catalogue → ℝ), seesRows J Y →
      ∀ᶠ n in atTop, Y ∘ U n = Y ∘ V) (hx : MemLp X 2 μ) :
    Tendsto (fun n => rowLift (hu n) hx) atTop (𝓝 (rowLift hv hx)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y,hy,⟨J,hJ⟩,he⟩ := dense_rows hx (show 0 < ε/3 by positivity)
  filter_upwards [h J Y hJ] with n hn
  have hm : rowLift (hu n) hy = rowLift hv hy := by
    apply Lp.ext
    exact (hy.comp_measurePreserving (hu n)).coeFn_toLp.trans
      ((show Y ∘ U n =ᵐ[μ.prod μ] Y ∘ V from Eventually.of_forall (congrFun hn)).trans
        (hy.comp_measurePreserving hv).coeFn_toLp.symm)
  refine lt_of_le_of_lt (dist_triangle _ (rowLift (hu n) hy) _) ?_
  rw [lift_dist,hm,dist_comm (rowLift hv hy),lift_dist]
  linarith

end Chord

end TetrominoDeposition.Cell
