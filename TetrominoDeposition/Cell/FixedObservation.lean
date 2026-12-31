/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.ControlSquare
public import TetrominoDeposition.Cell.StreamsClosure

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

lemma fixed_site {n : Counts} {b : Bits} {a : Time} (hn : good n)
    (ha : ¬ring n i a) (u : ℝ) :
    ∀ᶠ v in 𝓝 a, lineScore n (marks b) i (initialWindow v) .output u =
      lineScore n (marks b) i (initialWindow a) .output u := by
  simp only [← affine_height hn]
  rw [← nhdsLT_sup_nhdsGE,← nhdsGT_sup_nhdsWithin_singleton,eventually_sup,eventually_sup]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [quiet_left hn.1 (marks b) i a,self_mem_nhdsWithin] with v hv hlt
    apply congrArg (· - u * i)
    refine flow_quiet reads_real hn _ _ (le_of_lt hlt) ?_
    intro r hr hc
    rcases hr.2.eq_or_lt with rfl|he
    · exact ha (cover_iff.mp hc)
    · exact hv r ⟨hr.1,he⟩ hc
  · filter_upwards [quiet_right hn.1 (marks b) i a,self_mem_nhdsWithin] with v hv hlt
    exact congrArg (· - u * i) (flow_quiet reads_real hn _ _ (le_of_lt hlt) hv).symm
  · simp

lemma LocalTest.continuous (hg : LocalTest A G) (h : MarkedClocks α P N B) (u : ℝ) :
    Continuous (readMean P N B u G) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨D,hi,hb⟩ := hg.domination h u (t+1)
  refine continuousAt_of_dominated (F:=fun t => G ∘ scoreProfile N B u t)
    (.of_forall fun r => (hg.integrable h u r).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with v hv
    filter_upwards [hb] with ω hx
    simpa only [comp_apply,Real.norm_eq_abs] using (hx v (le_of_lt hv)).1
  · have hn : ∀ᵐ ω ∂P, ∀ i, ¬ring (N ω) i t.toNNReal :=
      ae_all_iff.mpr fun i => quiet_at h.1 i t.toNNReal
    filter_upwards [hn,search_event h.1] with ω hw he
    apply tendsto_nhds_of_eventually_eq
    have hall := A.finite_toSet.eventually_all.mpr
      (fun i _ => fixed_site (b:=B ω) he.1 (hw i) u)
    filter_upwards [(continuous_real_toNNReal.tendsto t).eventually hall] with v hv
    exact hg.agrees _ _ fun i hi => hv i hi

end TetrominoDeposition.Cell
