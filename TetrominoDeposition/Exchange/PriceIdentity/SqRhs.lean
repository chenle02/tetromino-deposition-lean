/-
Le Chen. Square integrability on any MarkedClocks law of the two squared terms
on the right side of FlatSide.Prices, at every horizon Time.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.LineScoreSq
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma sq_int_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u v : Ω → ℝ} {c0 : ℝ}
    (hu : Integrable (fun ω => (u ω) ^ 2) P) (hv : Integrable (fun ω => (v ω) ^ 2) P)
    (hu_m : AEStronglyMeasurable u P) (hv_m : AEStronglyMeasurable v P) :
    Integrable (fun ω => (u ω - v ω + c0) ^ 2) P := by
  have hmaj : Integrable (fun ω => 3 * (u ω) ^ 2 + 3 * (v ω) ^ 2 + 3 * c0 ^ 2) P :=
    ((hu.const_mul 3).add (hv.const_mul 3)).add (integrable_const _)
  have hmeas : AEStronglyMeasurable (fun ω => (u ω - v ω + c0) ^ 2) P := by
    have h1 : AEStronglyMeasurable (fun ω => u ω - v ω + c0) P := (hu_m.sub hv_m).add aestronglyMeasurable_const
    exact (h1.pow 2).congr (Filter.Eventually.of_forall fun ω => by simp)
  apply hmaj.mono' hmeas
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (u ω + v ω), sq_nonneg (v ω - c0), sq_nonneg (u ω - c0)]

lemma prices_rhs_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (r : Time) {A : Finset ℤ} (hA : A.Nonempty)
    (f : ℤ → ℝ) (c : ℤ) :
    Integrable (fun ω => (Gaussian.offered A hA f
        (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow r) .output 0) -
      lineScore (N ω) (marks (B ω)) c (initialWindow r) .output 0) ^ 2) P := by
  let u : ℤ → Ω → ℝ := fun i ω => lineScore (N ω) (marks (B ω)) i (initialWindow r) .output 0
  have hu_sq (i : ℤ) : Integrable (fun ω => (u i ω) ^ 2) P :=
    lineScore_sq_integrable (B := marks ∘ B) (cell_inputs hMC) i (initialWindow r) .output 0
  have hu_m (i : ℤ) : AEStronglyMeasurable (u i) P :=
    (lineScore_ae (B := marks ∘ B) (cell_inputs hMC) i (initialWindow r) .output 0).aestronglyMeasurable
  have hprof : ∀ i : ℤ, AEMeasurable (fun ω => u i ω) P := fun i => (hu_m i).aemeasurable
  have hg (i : ℤ) : Integrable (fun ω => (u i ω - u c ω + f i) ^ 2) P :=
    sq_int_sub_add (hu_sq i) (hu_sq c) (hu_m i) (hu_m c)
  exact offered_diff_sq_integrable hA hprof hg

end TetrominoDeposition.Exchange.PriceIdentity
