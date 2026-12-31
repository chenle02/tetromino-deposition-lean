module

public import TetrominoDeposition.Cell.InsertTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ClockField}

lemma point_meas (p : Tag) (T : Time) (k : ℕ) :
    Measurable (fun x : ClockField => point x p T k) := by
  have m : Measurable (fun x : ClockField => fun i : ℤ => x (i,p.2)) :=
    Measurable.of_eval fun i => measurable_pi_apply (i,p.2)
  exact (measurable_arrival p.1 T k).comp m

/-- Each actual point at the specified tag contributes one copy of
the sampled field paired with the point's time. -/
def distinguished (P : Measure Ω) (X : Ω → ClockField) (p : Tag) (T : Time) :=
  Measure.sum fun k : ℕ => (P.restrict {ω | k < X ω p T}).map
    (fun ω => (X ω,point (X ω) p T k))

lemma distinguished_integral (mx : Measurable X) (p : Tag) (T : Time)
    {F : ClockField × Time → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂distinguished P X p T) =
      ∫⁻ ω, ∑ k ∈ Finset.range (X ω p T), F (X ω, point (X ω) p T k) ∂P := by
  let s := fun k => {ω | k < X ω p T}
  let g k (ω : Ω) := (X ω,point (X ω) p T k)
  let f k := (s k).indicator (F ∘ g k)
  have ms (k : ℕ) : MeasurableSet (s k) := measurableSet_lt measurable_const mx.eval.eval
  have mg (k : ℕ) : Measurable (g k) := mx.prodMk ((point_meas p T k).comp mx)
  have mf (k : ℕ) : Measurable (f k) := (hF.comp (mg k)).indicator (ms k)
  rw [distinguished, lintegral_sum_measure]
  refine Eq.trans (b := ∑' k, ∫⁻ ω, f k ω ∂P) ?_ ?_
  · refine tsum_congr fun k => ?_
    unfold f
    rw [lintegral_indicator (ms k),lintegral_map hF (mg k)]
    rfl
  rw [← lintegral_tsum fun k => (mf k).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [tsum_eq_sum (s := Finset.range (X ω p T)) (fun k hk =>
    Set.indicator_of_notMem (show ω ∉ s k from fun h => hk (Finset.mem_range.mpr h)) _)]
  exact Finset.sum_congr rfl fun k hk =>
    Set.indicator_of_mem (show ω ∈ s k from Finset.mem_range.mp hk) _

end TetrominoDeposition.Cell
