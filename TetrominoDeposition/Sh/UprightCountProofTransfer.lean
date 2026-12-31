/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. One family of local tests and one moment
bound for every clock model. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofInduction
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Mix.ZeroTails.Box
public import TetrominoDeposition.Shells.Insertion.ActualProof
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Graphical (Counts Clocks)
open Variables (Scales)

universe u

variable {Ω Ω' Y : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Y]
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {N : Ω → Counts} {N' : Ω' → Counts}

lemma samples (h : Clocks P N) :
    Insertion.Original (P.prod P) (Prod.map (record N) (record N)) (paired P N) :=
  Insertion.original_clocks (Mix.ZeroTails.all_sticky h)

/-- The arbitrary two-sided input law is the same as the law used to choose the tests. Compare the
sampled records before adjoining Y. The measurable composition is as in Shells/GainLaw.lean. -/
lemma paired_eq (h : Clocks P N) (h' : Clocks P' N') :
    paired P N = paired P' N' := by
  have hf : Measurable (fun p : Counts × Cell.Bits => Cell.fieldOf p.1 p.2) :=
    Measurable.of_eval fun p => ((Cell.stream_measurable p.2).eval (a := p.1))
  have he : P.map (record N) = P'.map (record N') :=
    ((Cell.input_law (Mix.ZeroTails.all_sticky h) (Mix.ZeroTails.all_sticky h')).comp
      (Cell.store_meas.comp hf)).map_eq
  unfold paired
  rw [he]

/-- Transfer only the measurable representative. Raw attainment is
used on samples, where the records are almost surely regular. -/
lemma attained_iff {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Ω → AxisZ} {μ : Measure AxisZ} {T : ℝ} {b : AxisZ × Y → Rewards}
    {A : Set (AxisZ × Y)} (ho : Insertion.Original P f μ) (ma : MeasurableSet A)
    (ha : ∀ w, RegularAxis w.1 → (w ∈ A ↔ Reached T w.1 (b w))) :
    (∀ᵐ w ∂P.prod ν, Reached T (f w.1) (b (f w.1,w.2))) ↔
      ∀ᵐ w ∂μ.prod ν, w ∈ A := by
  have hp := ho.pres.prod (MeasurePreserving.id ν)
  rw [← hp.map_eq, ae_map_iff hp.measurable.aemeasurable (p := fun w => w ∈ A) ma]
  constructor
  · exact scale_attained ho ha
  · intro hm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho.regular,hm] with w hx hw
    exact (ha _ hx).mp hw

lemma uniform_of_fixed {v r B W C : ℝ} {p D : ℕ} {K : ℝ≥0∞} {G : Centre → Set AxisZ}
    (h : Clocks P N) (h' : Clocks P' N')
    (hu : FixedUniform (P.prod P) (Prod.map (record N) (record N)) (paired P N)
      v r B W C p D K G) :
    Uniform P' N' v r B W C p D K G := by
  intro Y _ ν _ T b hb
  obtain ⟨E,he,hm⟩ := hu Y ν T b hb
  obtain ⟨A,ma,ha⟩ := reads_reached hb T
  refine ⟨E,he,?_⟩
  intro I _ z hp hext ht
  have heq := paired_eq h h'
  have ha' := (attained_iff (ν := ν) (samples h') ma ha).mp ht
  rw [← heq] at ha'
  have hmo := hm I z hp hext ((attained_iff (samples h) ma ha).mpr ha')
  rw [heq] at hmo
  exact hmo

/-- Choose one model in the given universe, then use its tests,
bounds and scale thresholds for all the other models. -/
lemma estimate {S : Scales} {v : ℝ → ℝ} {read : Insertion.Reader}
    (hs : S.Physical v) (hker : Addition.Kernels.{u} read)
    (hshare : Addition.Shared.{u} read S (v 0)) :
    Estimate.{u} S (v 0) := by
  obtain ⟨Ω, _, P, _, N, _, h⟩ := Cell.bits_exist.{u} 1
  have ho := samples h.1
  have hc : ∀ X, RegularAxis X → Cutting X := fun X _ => CuttingPlanarity.cutting X
  have : IsProbabilityMeasure (paired P N) := by
    rw [← ho.pres.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff ho.pres.measurable.aemeasurable).mpr inferInstance
  intro C hC p hp ξ hξ
  obtain ⟨G,hG⟩ := estimate_fixed (S := S) (v := v) ho hc
    (fun _ _ => source_draw h.1 ho hc hs hker hshare) C hC p hp ξ hξ
  refine ⟨G,fun D => ?_⟩
  obtain ⟨K,hK,hf⟩ := hG D
  refine ⟨K,hK,?_⟩
  filter_upwards [hf] with r hr Ω' _ P' _ N' h'
  have ht := hr.1
  rw [paired_eq h.1 h'] at ht
  exact ⟨ht,uniform_of_fixed h.1 h' hr.2⟩

end TetrominoDeposition.Sh.Upright.Counting
