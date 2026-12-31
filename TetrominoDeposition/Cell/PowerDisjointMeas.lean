/-
Le Chen. F12c flat-height event measure regularity and outer-measure limit
bound through measurable supersets. Target PowerDisjointTarget.lean untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointTarget
public import TetrominoDeposition.Cell.ComparisonLaw
public import TetrominoDeposition.Cell.ScoreClosure
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace DisjCert

/-- FlatScore on good clocks with s <= t equals the flat window lineScore. -/
theorem flatScore_eq_lineScore {n : Counts} (hn : good n) {bm : Bits} {s t : Time}
    (hst : s ≤ t) (y : ℤ) :
    FlatScore n bm s t y = lineScore n (marks bm) y ⟨(s, t), hst⟩ .output 0 := by
  have h := SpatialTest.run_score hn (marks bm) hst y 0
  simpa [FlatScore] using h

/-- FlatScore is a.e. measurable on marked clocks via the confirmed score reader. -/
theorem aemeasurable_flatScore {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits}
    (hM : MarkedClocks α P N B) (s t : Time) (y : ℤ) (hst : s ≤ t) :
    AEMeasurable (fun ω => FlatScore (N ω) (B ω) s t y) P := by
  obtain ⟨read, hread, hreq⟩ := scoreLaws.{u}.2.1
  have hNmeas : Measurable N := hM.1.1
  have hBmeas : Measurable (fun ω => marks (B ω)) := marks_meas.comp hM.2.1
  have hpair : Measurable (fun ω => (N ω, marks (B ω))) := hNmeas.prodMk hBmeas
  let w : Window := ⟨(s, t), hst⟩
  have hp : Measurable (fun v : ScoreField => (v y w .output 0).1) :=
    measurable_id.eval.eval.eval.eval.fst
  have hg : Measurable (fun ω => (read (N ω, marks (B ω)) y w .output 0).1) :=
    hp.comp (hread.comp hpair)
  have hAE : (fun ω => FlatScore (N ω) (B ω) s t y) =ᵐ[P]
      (fun ω => (read (N ω, marks (B ω)) y w .output 0).1) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    have h1 := flatScore_eq_lineScore hω.1 (bm := B ω) hst y
    have h2 := congrArg (fun sc : ScoreField => (sc y w .output 0).1)
      (hreq (N ω) hω.1 hω.2 (marks (B ω)))
    change FlatScore (N ω) (B ω) s t y = (read (N ω, marks (B ω)) y w .output 0).1
    rw [h1]
    exact h2.symm
  exact hg.aemeasurable.congr hAE.symm

/-- A measurable hull for the flat-height threshold set with exact outer-measure
and set equality modulo P-null sets. -/
theorem measurable_hull_flatScore {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits}
    (hM : MarkedClocks α P N B) (s t : Time) (y : ℤ) (z : ℤ) (hst : s ≤ t) :
    ∃ T : Set Ω, MeasurableSet T ∧
      {ω : Ω | (z : ℝ) ≤ FlatScore (N ω) (B ω) s t y} =ᵐ[P] T := by
  obtain ⟨g, hg, hgeq⟩ := aemeasurable_flatScore hM s t y hst
  refine ⟨{ω : Ω | (z : ℝ) ≤ g ω}, measurableSet_le measurable_const hg, ?_⟩
  filter_upwards [hgeq] with ω hω
  rw [hω]

/-- Outer measure of any set (no measurability assumed) bounded through measurable
supersets with additive error tending to 0. -/
theorem outer_le_of_supersets {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Set Ω) (M : ℕ → Set Ω) (B : ℝ≥0∞) (err : ℕ → ℝ)
    (hsub : ∀ n, s ⊆ M n)
    (hP : ∀ n, P (M n) ≤ B + ENNReal.ofReal (err n))
    (herr : Tendsto err atTop (𝓝 0)) :
    P s ≤ B := by
  have hle : ∀ n : ℕ, P s ≤ B + ENNReal.ofReal (err n) :=
    fun n => le_trans (measure_mono (hsub n)) (hP n)
  have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (err n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal herr
  have hadd : Tendsto (fun n : ℕ => B + ENNReal.ofReal (err n)) atTop (𝓝 (B + 0)) :=
    tendsto_const_nhds.add hof
  have hc : Tendsto (fun _ : ℕ => P s) atTop (𝓝 (P s)) := tendsto_const_nhds
  simpa only [add_zero] using le_of_tendsto_of_tendsto' hc hadd hle

end DisjCert

end TetrominoDeposition.Cell
