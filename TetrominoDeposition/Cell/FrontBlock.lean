/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.RandomIndex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {m : ℕ} {T : Time} {u : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def batch (side : EndFixed) (u : ℝ) (T : Time) (m : ℕ) (z : ℤ) (X : ScoreField) :=
  blockGains side u T m X z

lemma batch_meas (side : EndFixed) (u : ℝ) (T : Time) (m : ℕ) (z : ℤ) :
    Measurable (batch side u T m z) := block_meas side u T m z

lemma front_step (h : Inputs μ P N B) (z : ℤ)
    (hv : P.map (scoreFromZero N B .input u 0 T) = ν)
    (ih : ∀ y, HasLaw (batch .input u T m y ∘ sampleScores N B) (draws m ν) P) :
    HasLaw (batch .input u T (m+1) z ∘ sampleScores N B) (draws (m+1) ν) P := by
  let X := sampleScores N B
  let f := observe .input u T z
  let g (i : ℤ) := batch .input u T m (z+i)
  have mf := observe_meas .input u T z
  have mg (i : ℤ) : Measurable (g i) := batch_meas _ _ _ _ _
  obtain ⟨hi,hd⟩ := field_split h T
  have e : f ∘ beforeScores T ∘ X = f ∘ X :=
    funext fun ω => first_block T T le_rfl z u (X ω)
  have h₁ : IndepFun (f ∘ X) (laterScores T ∘ X) P := by
    rw [← e]
    exact hi.comp mf measurable_id
  have hx : P.map (Prod.fst ∘ f ∘ X) = ν := (same_score h .input u T z).map_eq.trans hv
  have hy (i : ℤ) : P.map (g i ∘ laterScores T ∘ X) = draws m ν :=
    (hd.comp (mg i)).map_eq.trans (ih (z+i)).map_eq
  exact picked_law mg (mf.comp_aemeasurable hd.aemeasurable_snd)
    hd.aemeasurable_fst h₁ hx hy

end TetrominoDeposition.Cell
