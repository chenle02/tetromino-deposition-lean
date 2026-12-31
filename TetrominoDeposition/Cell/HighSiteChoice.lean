/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.HighOutput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma choose_high_site (hc : MarkedClocks α P N M)
    (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) :
    ∃ J : Ω → ℤ, IndepFun J (resumeAt (t+s) ∘ recordOf N (marks ∘ M)) P ∧
      Measurable J ∧ ∀ᵐ ω ∂P, ω ∈ highOutputs N M t s w G c →
        G (J ω) ∧ c < lineScore (N ω) (marks (M ω)) (J ω) (spanWindow t s) .output w := by
  obtain ⟨F,hF,h⟩ := choose_test_site _ (high_site_meas t s w G c)
  have hi := cell_inputs hc
  let R := atCut (t+s) ∘ recordOf N (marks ∘ M)
  refine ⟨F ∘ R,(cut_inputs hi (t+s)).1.comp hF measurable_id,
    hF.comp ((atCut_meas _).comp (record_meas hi)),?_⟩
  filter_upwards [search_event hc.1] with ω hn
  have eq := high_site_iff hn.1 hn.2 (marks (M ω)) t s w G c
  rintro ⟨z,hz⟩
  exact (eq _).mp (h (R ω) ⟨z,(eq _).mpr hz⟩)

end Chord

end TetrominoDeposition.Cell
