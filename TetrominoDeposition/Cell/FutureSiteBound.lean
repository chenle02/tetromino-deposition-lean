/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PrescribedShift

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

lemma future_site_bound (hc : MarkedClocks α P N M)
    {J : Ω → ℤ} (hi : IndepFun J (resumeAt t ∘ recordOf N (marks ∘ M)) P)
    (hm : Measurable J) (G : ℤ → Prop) (F : ℤ → ℤ) (U : ℤ → ℝ) (hD : 0 ≤ D)
    (hb : ∀ z, G z → P.real (joinFailure N M t s z (F z) (U z)) ≤ D) :
    P.real {ω | G (J ω) ∧ ω ∈ joinFailure N M t s (J ω) (F (J ω)) (U (J ω))} ≤ D := by
  classical
  let A := fun z => if G z then (connectsAt s z (F z) (U z))ᶜ else ∅
  have hA (z : ℤ) : MeasurableSet (A z) := by
    unfold A
    split
    · exact (connects_meas _ _ _ _).compl
    · exact MeasurableSet.empty
  have hu (z : ℤ) :
      P.real ((resumeAt t ∘ recordOf N (marks ∘ M)) ⁻¹' A z) ≤ D := by
    unfold A
    split
    · next h =>
      rw [measureReal_congr (connection_failure hc t s z (F z) (U z))]
      exact hb z h
    · simpa using hD
  refine le_trans (real_event_le ?_) (countable_choice_bound hi hm A hA hD hu)
  filter_upwards [search_event hc.1] with ω hn h
  simp only [A,ite_eq_left h.1]
  exact (not_congr (connects_after hn.1 (marks (M ω)) t s (J ω) (F (J ω)) (U (J ω)))).mpr h.2

end Chord

end TetrominoDeposition.Cell
