/-
Le Chen. Integrability of the restricted maxima and the total omitted height. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstLoss
public import TetrominoDeposition.Endgame.TripleSeparatedMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : unitInterval}
  {data : LocalData Ω} {μ : Gaussian.Law} {n : ℕ} {j : ℤ} {d C u : ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- The full centered height at j is the gain plus the input coordinate.
Subtract the integrable omission before passing to the independent law. -/
lemma best_integrable (hc : MarkedClocks θ P data.N data.A)
    (hj : j ∈ Gaussian.radius (Offers.window data.B d n))
    (hx : Integrable (fun X => X j) μ) (hg : Integrable (data.gain n j) (P.prod μ))
    (hl : Moment (P.prod μ) (lost data d n j) 1 C u) :
    Integrable (fun w : Input => Offers.best (Offers.cut data.B d n) (w.1 j) w.2)
      ((P.map (rows data n)).prod μ) := by
  let f : Input → ℝ := fun w => Offers.best (Offers.cut data.B d n) (w.1 j) w.2
  have hm : Measurable f := value_meas (Offers.cut data.B d n) j
  have hv : Integrable (fun w => data.gain n j w + w.2 j) (P.prod μ) := hg.add (hx.comp_snd P)
  have hi : Integrable (gap data d n j) (P.prod μ) := by
    refine (Separation.moment_one hl).abs.mono'
      (hv.aestronglyMeasurable.sub (hm.comp (pair_meas hc n)).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Cell.search_event (Cell.cell_inputs hc).1)] with w h
    rw [Real.norm_eq_abs]
    exact abs_gap h.1 hj
  rw [← pair_law μ hc n]
  refine (integrable_map_measure hm.aestronglyMeasurable (pair_meas hc n).aemeasurable).mpr ?_
  exact (hv.sub hi).congr (Eventually.of_forall fun w =>
    sub_sub_cancel (data.gain n j w + w.2 j) (f (pair data n w)))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma total_estimate (hl : ∀ j : ℤ, Moment (P.prod μ) (lost data d n j) 1 C u) :
    Integrable (total data d n) (P.prod μ) ∧
      (∫ w, total data d n w ∂P.prod μ) ≤
        ((Gaussian.radius (Offers.window data.B d n)).card : ℝ) * (C * u) := by
  let I := Gaussian.radius (Offers.window data.B d n)
  have hi (j : ℤ) (_ : j ∈ I) : Integrable (fun w => |lost data d n j w|) (P.prod μ) :=
    (Separation.moment_one (hl j)).abs
  refine ⟨integrable_finsetSum I hi, ?_⟩
  unfold total
  rw [integral_finsetSum I hi]
  calc
    _ ≤ ∑ _j ∈ I, C * u := Finset.sum_le_sum fun j _ => by
      simpa only [Real.rpow_one] using (hl j).2.2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end TetrominoDeposition.Endgame.Triple.FirstInterval
