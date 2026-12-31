/-
Le Chen. Step 2 of the physical stationary bridge: the same σ and the same speed on every
marked clock space at the same α, by law transfer. Statement:
Cell/StationaryPhysicalTarget.lean.
-/
module

public import TetrominoDeposition.Cell.StationaryPhysical
public import TetrominoDeposition.Cell.RealReader
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Graphical.Stop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables

universe u

namespace StationaryPhysicalProof

/-- One height coordinate as a measurable function of the clock record and
the profile. The identity holds for every record, not only good clocks. -/
lemma height_reader (t : Time) (i : ℤ) :
    ∃ R : (Counts × Bits) × Profile ℝ → ℝ, Measurable R ∧
      ∀ n b Y, height n b t i Y = R ((n, b), Y) := by
  obtain ⟨read, hr, he⟩ := real_flow_causal 0 t i
  refine ⟨fun z => read (stopped z.1.1 (marks z.1.2) t, z.2), ?_, fun n b Y => he _ _ _⟩
  exact hr.comp (((measurable_stopped t).comp
    (measurable_fst.fst.prodMk (marks_meas.comp measurable_fst.snd))).prodMk measurable_snd)

/-- Equal laws of the records give equal laws of (record, profile) under the
product with any probability law of the profile. -/
lemma record_map_eq {Ω Ω' C : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace C] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : Ω → C} {Z' : Ω' → C} (hZ : Measurable Z)
    (hZ' : Measurable Z') (hid : P.map Z = P'.map Z') (σ : Measure (Profile ℝ))
    [IsProbabilityMeasure σ] :
    (P.prod σ).map (Prod.map Z id) = (P'.prod σ).map (Prod.map Z' id) := by
  rw [← Measure.map_prod_map _ _ hZ measurable_id,
    ← Measure.map_prod_map _ _ hZ' measurable_id, hid]

theorem transfer : StationaryPhysicalTransfer.{u} := by
  intro Ω _ X ν hf hi Ω' _ P _ N M hc t
  have hS := stationaryPhysical X hf hi
  have : IsProbabilityMeasure (physicalLaw X ν) := hS.1
  obtain ⟨hl, hg⟩ := hS.2.2.2.2 t
  set σ := physicalLaw X ν
  choose R hR hRe using height_reader t
  -- the records on both spaces and their common law
  have hZ : Measurable fun ω => (X.N ω, X.B ω) := X.clocks.1.1.prodMk X.clocks.2.1
  have hZ' : Measurable fun ω => (N ω, M ω) := hc.1.1.prodMk hc.2.1
  have hmap := record_map_eq hZ hZ' (input_law X.clocks hc).map_eq σ
  set Ψ := Prod.map (fun ω => (X.N ω, X.B ω)) (id : Profile ℝ → Profile ℝ)
  set Ψ' := Prod.map (fun ω => (N ω, M ω)) (id : Profile ℝ → Profile ℝ)
  have hΨ : Measurable Ψ := hZ.prodMap measurable_id
  have hΨ' : Measurable Ψ' := hZ'.prodMap measurable_id
  -- repinned height law
  have hF : Measurable fun z : (Counts × Bits) × Profile ℝ => Ages.repin (fun i => R i z) :=
    Measurable.of_eval fun i => (hR i).sub (hR 0)
  have eF : (fun p : Ω × Profile ℝ =>
      Ages.repin (fun i => height (X.N p.1) (X.B p.1) t i p.2)) =
      (fun z => Ages.repin (fun i => R i z)) ∘ Ψ := by
    funext p; simp only [Function.comp_def, Ψ, Prod.map, id, hRe]
  have eF' : (fun p : Ω' × Profile ℝ =>
      Ages.repin (fun i => height (N p.1) (M p.1) t i p.2)) =
      (fun z => Ages.repin (fun i => R i z)) ∘ Ψ' := by
    funext p; simp only [Function.comp_def, Ψ', Prod.map, id, hRe]
  refine ⟨⟨by rw [eF']; exact (hF.comp hΨ').aemeasurable, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [eF', ← Measure.map_map hF hΨ', ← hmap, Measure.map_map hF hΨ, ← eF, hl.map_eq]
  -- the gain as a function of the record
  all_goals
    have hG : Measurable fun z : (Counts × Bits) × Profile ℝ => R i z - z.2 i :=
      (hR i).sub (measurable_pi_apply i |>.comp measurable_snd)
    have eG : (fun p : Ω × Profile ℝ => height (X.N p.1) (X.B p.1) t i p.2 - p.2 i) =
        (fun z : (Counts × Bits) × Profile ℝ => R i z - z.2 i) ∘ Ψ := by
      funext p; simp only [Function.comp_def, Ψ, Prod.map, id, hRe]
    have eG' : (fun p : Ω' × Profile ℝ => height (N p.1) (M p.1) t i p.2 - p.2 i) =
        (fun z : (Counts × Bits) × Profile ℝ => R i z - z.2 i) ∘ Ψ' := by
      funext p; simp only [Function.comp_def, Ψ', Prod.map, id, hRe]
  · rw [eG', ← integrable_map_measure hG.aestronglyMeasurable hΨ'.aemeasurable, ← hmap,
      integrable_map_measure hG.aestronglyMeasurable hΨ.aemeasurable, ← eG]
    exact (hg i).1
  · rw [eG', ← (hg i).2, eG]
    simp only [Function.comp_def]
    rw [← integral_map hΨ'.aemeasurable hG.aestronglyMeasurable, ← hmap,
      integral_map hΨ.aemeasurable hG.aestronglyMeasurable]

end StationaryPhysicalProof

end TetrominoDeposition.Cell
