module

public import TetrominoDeposition.Ring.Distinguish
public import TetrominoDeposition.Ring.Symmetry
public import TetrominoDeposition.Ring.PoissonBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped ENNReal

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}
  {s : Finset ℕ} {j : ℕ} {D : Set (Time → ℕ)}

/-- No probability of a prefix or of a count event is inverted. -/
lemma selected_mass (h : Inputs μ P N B) (hs : ∀ k ∈ s, k < j) (v : ℕ → ZMod L)
    (hd : MeasurableSet D) (T : Time) (i : ZMod L) :
    P ((sites L ∘ N) ⁻¹' selected j s v D T i) =
      ∫⁻ u in Ioc (0 : ℝ) (T : ℝ), ∫⁻ ω,
        (trial j s v D).indicator (fun _ => (1:ℝ≥0∞))
          (plant i u.toNNReal (sites L (N ω)),u.toNNReal) ∂P := by
  let S := selected j s v D T i
  have hm : MeasurableSet ((sites L ∘ N) ⁻¹' S) :=
    ((sites_meas L).comp h.1.1) (selected_meas j s v hd T i)
  rw [← ring_insertion h i T _ (measurable_const.indicator (trial_meas j s v hd))]
  have e : P ((sites L ∘ N) ⁻¹' S) =
      ∫⁻ ω, ((sites L ∘ N) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
    rw [lintegral_indicator hm, setLIntegral_const, one_mul]
  refine e.trans (lintegral_congr_ae ?_)
  filter_upwards [regular_ae h.1] with ω hn
  rw [distinguish hn hs]
  by_cases he : sites L (N ω) ∈ S
  · exact (indicator_of_mem (show ω ∈ (sites L ∘ N) ⁻¹' S from he) _).trans
      (indicator_of_mem he (fun _ => (1:ℝ≥0∞))).symm
  · exact (indicator_of_notMem (show ω ∉ (sites L ∘ N) ⁻¹' S from he) _).trans
      (indicator_of_notMem he (fun _ => (1:ℝ≥0∞))).symm

lemma selected_symmetry (h : Inputs μ P N B) (hs : ∀ k ∈ s, k < j) (v : ℕ → ZMod L)
    (hd : MeasurableSet D) (T : Time) (i i' : ZMod L) :
    P ((sites L ∘ N) ⁻¹' selected j s v D T i) =
    P ((sites L ∘ N) ⁻¹' selected j s v D T i') := by
  rw [selected_mass h hs v hd,selected_mass h hs v hd]
  refine lintegral_congr fun u => lintegral_congr fun ω => ?_
  have e := trial_plant j s v D i i' u.toNNReal (sites L (N ω))
  by_cases he : (plant i u.toNNReal (sites L (N ω)),u.toNNReal) ∈ trial j s v D
  · rw [indicator_of_mem he, indicator_of_mem (e.mp he)]
  · rw [indicator_of_notMem he, indicator_of_notMem (mt e.mpr he)]

/-- The reader is independent of every measurable event of the entire
total clock. Its entries are independent uniform residues. -/
theorem uniform_anchors (L : ℕ) [NeZero L] (h : Inputs μ P N B) :
    let C := sites L ∘ N
    IID P (uniformOn univ) (anchor ∘ C) ∧ IndepFun (total ∘ C) (anchor ∘ C) P := by
  have mc := (sites_meas L).comp h.1.1
  have mk := (total_meas L).comp mc
  have mx := (anchor_meas L).comp mc
  refine anchors_of_cylinders mk mx (cylinders_of_symmetry mk mx (total_unbounded L h.1)
    ?_ (fun _ _ hs v _ hd T i i' => selected_symmetry h hs v hd T i i'))
  filter_upwards [regular_ae h.1] with ω hn using total_mono L hn

end TetrominoDeposition.Ring
