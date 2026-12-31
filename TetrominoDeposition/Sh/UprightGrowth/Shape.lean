/-
Le Chen. I1. The common speed, Chapter 20. Compare Sh/AnchorShape.
-/
module

public import TetrominoDeposition.Sh.UprightGrowth.Physical
public import TetrominoDeposition.Sh.AnchorProof

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical

universe u

lemma rate_mem : (3/4:ℝ) ∈ Ioc (0:ℝ) 1 := by constructor <;> norm_num

theorem speedShape : SpeedShape.{u} := by
  obtain ⟨g,hg,hc,he,hl,hb⟩ := anchorLayer.{u}.2.2.2.2.2.2.2 _ rate_mem
  refine ⟨g,⟨he,hc,?_,?_⟩,hl,fun u => (le_max_right _ _).trans (hb u).1⟩
  · exact zero_le_one.trans ((le_max_left _ _).trans (hb 0).1)
  intro Ω _ P _ N hn
  have h (u : ℝ) : speed P N u = g u :=
    tendsto_nhds_unique (mean_limit hn u) (hg Ω P N hn .output 0 u).2
  refine ⟨h, fun u => ⟨fun t i => field_int hn t u i,?_,?_⟩⟩
  · intro t
    rw [← h u]
    exact mean_le hn t u
  · rw [← h u]
    exact mean_limit hn u

end TetrominoDeposition.Sh.Upright.Growth
