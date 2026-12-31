/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmInverse
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

def emptyFilm : Film :=
  ⟨(fun _ _ => 0,marks (fun _ => false)),
    fun _ => ⟨rfl,monotone_const,continuous_const.isCadlag⟩,fun _ => rfl⟩

omit [IsProbabilityMeasure P] in
lemma film_lift (hc : MarkedClocks α P N M) :
    ∃ f : Ω → Film, Measurable f ∧
      ∀ᵐ ω ∂P, tape (f ω) = (N ω,marks (M ω)) := by
  classical
  let X := recordOf N (marks ∘ M)
  have hm : Measurable X := record_meas (cell_inputs hc)
  have he : ∀ᵐ ω ∂P, X ω ∈ filmSpace :=
    hc.1.2.1.mono fun _ h => ⟨h,fun _ => rfl⟩
  obtain ⟨D,hD,hd,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let Y : Ω → Catalogue := fun ω => if ω ∈ D then tape emptyFilm else X ω
  have hY : Measurable Y := Measurable.ite hd measurable_const hm
  have hv (ω) : Y ω ∈ filmSpace := by
    unfold Y
    split
    · exact emptyFilm.property
    next h => exact Classical.byContradiction fun k => h (hD k)
  refine ⟨fun ω => ⟨Y ω,hv ω⟩,hY.subtype_mk,?_⟩
  have hn : ∀ᵐ ω ∂P, ω ∉ D := ae_iff.mpr (by simpa using hz)
  exact hn.mono fun _ hw => ite_eq_right hw

omit [IsProbabilityMeasure P] in
lemma film_law {f : Ω → Film} (hc : MarkedClocks α P N M) (hm : Measurable f)
    (hf : ∀ᵐ ω ∂P, tape (f ω) = (N ω,marks (M ω))) :
    IdentDistrib (fun ω => (N ω,M ω)) (fun g => (frames g,flags g)) P (P.map f) := by
  have h := frames_meas.prodMk flags_meas
  refine ⟨(hc.1.1.prodMk hc.2.1).aemeasurable,h.aemeasurable,?_⟩
  rw [Measure.map_map h hm]
  apply Measure.map_congr
  filter_upwards [hf] with ω hω
  exact congrArg (fun r : Catalogue => (r.1,fun p => (r.2 p).2)) hω.symm

end Chord

end TetrominoDeposition.Cell
