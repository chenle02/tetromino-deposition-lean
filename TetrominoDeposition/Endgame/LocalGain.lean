/-
Le Chen. The measured gain and losses on the product with the profile. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {A : Ω → Bits} {H : Ω → Profile ℝ}

lemma height_meas (hn : Measurable N) (hb : Measurable A) (hh : Measurable H)
    (s : Time) (y : ℤ) :
    Measurable fun ω => height (N ω) (A ω) s y (H ω) := by
  obtain ⟨read,hm,he⟩ := real_flow_causal 0 s y
  simp only [height,he]
  exact hm.comp (((measurable_stopped s).comp (hn.prodMk (marks_meas.comp hb))).prodMk hh)

variable {P : Measure Ω} [IsProbabilityMeasure P] {D : LocalData Ω}
  {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}

omit [IsProbabilityMeasure P] in
lemma gain_meas (h : MarkedClocks α P D.N D.A) (s : Time) (y : ℤ) :
    Measurable (D.gain s y) :=
  ((height_meas (h.1.1.comp measurable_fst) (h.2.1.comp measurable_fst)
    measurable_snd s y).sub measurable_const).sub measurable_snd.eval

lemma good_pair (h : MarkedClocks α P D.N D.A) (μ : Gaussian.Law)
    [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂P.prod μ, good (D.N w.1) :=
  Measure.quasiMeasurePreserving_fst.ae (depth_and_good (cell_inputs h).1).2

lemma limited_ae (h : MarkedClocks α P D.N D.A) (k : Cut) (s : Time)
    (y : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    AEMeasurable (fun w => limited k y r (D.N w.1) (D.A w.1) s w.2) (P.prod μ) := by
  refine (read_meas (h.1.1.comp measurable_fst) (h.2.1.comp measurable_fst)
    measurable_snd k s y r).aemeasurable.congr ?_
  filter_upwards [good_pair h μ] with w hw
  exact read_eq hw hr

lemma loss_meas (h : MarkedClocks α P D.N D.A) (k : Cut) (s : Time)
    (y : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    AEMeasurable (D.loss k s y r) (P.prod μ) :=
  (height_meas (h.1.1.comp measurable_fst) (h.2.1.comp measurable_fst)
    measurable_snd s y).aemeasurable.sub (limited_ae h k s y hr)

end TetrominoDeposition.Endgame
