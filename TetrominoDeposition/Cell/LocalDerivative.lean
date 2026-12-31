/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.GeneratorDerivative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {F G : Profile ℝ → ℝ} {T : ℝ}

open scoped Topology

lemma error_small (hg : LocalTest A G) (h : MarkedClocks α P N B) (t u : ℝ) :
    Tendsto (fun r => (∫ ω in errorSet N B A t r, G (scoreProfile N B u (t+r) ω) ∂P) / r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,hi,hb⟩ := hg.domination h u (t+1)
  refine rare_limit (S:=errorSet N B A t) (V:=fun r => G ∘ scoreProfile N B u (t+r))
    (halo A).card (fun _ hr => error_mass h A t hr.le) hi
    (fun _ => hg.integrable h _ _) ?_
  filter_upwards [(gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono
    nhdsWithin_le_nhds] with r hr
  filter_upwards [hb] with ω hw
  exact (hw (t+r) (add_le_add_right (le_of_lt hr) t)).2

lemma generator_formula (hg : LocalTest A G) (h : MarkedClocks α P N B)
    (u : ℝ) (hy : ∀ p, LocalTest (neighbours p A) (G ∘ siteLaunch u p)) :
    GeneratorFormula α P N B u A G := by
  refine ⟨(hg.continuous h u).continuousOn,fun t ht => ⟨hg.integrable h _ _,?_⟩⟩
  refine right_increment (k:=(halo A).card) ?_ (error_small hg h t u)
  exact fun r hr => small_window hg h ht hr.le u hy

end TetrominoDeposition.Cell
