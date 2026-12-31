/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.FrontBlock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {m : ℕ} {T : Time} {u : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma back_step (h : Inputs μ P N B) (z : ℤ)
    (hv : P.map (scoreFromZero N B .output u 0 T) = ν)
    (ih : ∀ y, HasLaw (batch .output u T m y ∘ sampleScores N B) (draws m ν) P) :
    HasLaw (batch .output u T (m+1) z ∘ sampleScores N B) (draws (m+1) ν) P := by
  let a : Time := m*T
  let X := sampleScores N B
  let f := observe .output u T z
  let g (i : ℤ) := batch .output u T m (z+i)
  have mf := observe_meas .output u T z
  have mg (i : ℤ) : Measurable (g i) := batch_meas _ _ _ _ _
  obtain ⟨hi,hd⟩ := field_split h a
  have hx : P.map (Prod.fst ∘ f ∘ laterScores a ∘ X) = ν :=
    (hd.comp mf.fst).map_eq.trans ((same_score h .output u T z).map_eq.trans hv)
  have e (i : ℤ) (ω : Ω) : g i (beforeScores a (X ω)) = g i (X ω) :=
    past_gain _ a T u m (z+i) le_rfl
  have hy (i : ℤ) : P.map (g i ∘ beforeScores a ∘ X) = draws m ν :=
    (congrArg (Measure.map · P) (show g i ∘ beforeScores a ∘ X = g i ∘ X
      from funext (e i))).trans (ih (z+i)).map_eq
  have d := picked_law mg (mf.comp_aemeasurable hd.aemeasurable_fst)
    ((before_meas a).comp_aemeasurable hd.aemeasurable_snd)
    (hi.symm.comp mf measurable_id) hx hy
  change HasLaw (fun ω => Fin.cons (f (laterScores a (X ω))).1
    (g (f (laterScores a (X ω))).2 (beforeScores a (X ω))) : Ω → Gains (m+1)) _ _ at d
  simp only [e] at d
  exact d

end TetrominoDeposition.Cell
