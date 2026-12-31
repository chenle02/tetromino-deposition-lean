/-
Le Chen. The count cost for a single word, including both zero indices. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ColumnCost
public import TetrominoDeposition.Ring.FunctionVariance
public import TetrominoDeposition.Ring.RandomCost
public import TetrominoDeposition.Ring.ComparisonClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

theorem wordCost.{u} : WordCost.{u} := by
  have hc : 0 < costBound := by unfold costBound; positivity
  refine ⟨costBound,hc,?_⟩
  intro α L _ hL S _ P _ Z h F hf Y f
  obtain ⟨hF,hf'⟩ := cost_observation hL h hf
  have hi (j : ℕ) : Integrable (Y j) P := prefix_integrable h j F
  have hs (j : ℕ) : 1/(L:ℝ) ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ costBound / (L:ℝ) := by
    unfold f Y
    rw [hf',hf']
    exact cost_steps hL h j
  refine ⟨fun j => ⟨hi j,hs j⟩,?_,cost_variance hc hs⟩
  intro j n N hm hn hind
  have hy : ∀ᵐ ω ∂P, Monotone (fun k => Y k ω) := by
    filter_upwards [h.fits_ae (cell_admissible hL α)] with ω hw
    refine monotone_nat_of_le_succ fun k => hF ?_
    have hk := hw (k+1)
    rw [List.range_succ,List.map_append,List.map_singleton] at hk
    unfold height
    rw [List.range_succ,List.map_append,List.map_singleton,run_snoc]
    exact launch_grows (fits_snoc hk).2 _
  have m (k : ℕ) : Measurable (fun z : Stream L => F (height z k)) := by
    simp_rw [height,prefix_list]
    exact (measurable_of_countable (fun w : Fin k → Letter L => F (run (List.ofFn w) 0))).comp
      (Measurable.of_eval fun i => measurable_pi_apply i.val)
  exact random_cost hc Y hi hy hs j n N hm hn
    (fun k => hind.comp measurable_id (show Measurable
      (fun z : Stream L => |F (height z (j+n)) - F (height z (j+k))|) from by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((m (j+n)).sub (m (j+k))).norm))

end TetrominoDeposition.Ring
