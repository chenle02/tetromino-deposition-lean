/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.SeparationCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

lemma separation_prob (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r t : Time) (m : ℕ) :
    (∫⁻ ω, separation u r t m (parentRecord N B R ω) ∂P) =
      P {ω | ancestor u r t (parentRecord N B R ω) 0 ≠
        ancestor u r t (parentRecord N B R ω) m} := by
  let E := {ω | readAncestor u r t (parentRecord N B R ω) 0 ≠
    readAncestor u r t (parentRecord N B R ω) m}
  have hm := (readAncestor_meas u r t).comp (parentRecord_meas h hr)
  have he : MeasurableSet E := (measurableSet_eq_fun hm.eval hm.eval).compl
  have hx : P E = P {ω | ancestor u r t (parentRecord N B R ω) 0 ≠
        ancestor u r t (parentRecord N B R ω) m} := by
    apply measure_congr
    filter_upwards [(depth_and_good h.1).2] with ω hw
    simp only [E,mem_ofPred_eq,readAncestor_eq (p:=parentRecord N B R ω) hw]
  rw [← hx,← lintegral_indicator_one he]
  exact lintegral_congr fun ω => by simp [separation,E,indicator]

lemma separation_mean (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r t : Time) (m : ℕ) :
    let H := parentRecord N B R
    let F := fun ω => ((min (descendants u r t (H ω)).ncard m : ℕ) : ℝ)
    Integrable F P ∧ (∫ ω, F ω ∂P) =
      P.real {ω | ancestor u r t (H ω) 0 ≠ ancestor u r t (H ω) m} := by
  intro H F
  let g := incoming u r t (separation u r t m) ∘ H
  have hm : AEMeasurable g P := incoming_meas h hr (separation_meas u r t m) u r t
  have hi : (∫⁻ ω, g ω ∂P) = P {ω | ancestor u r t (H ω) 0 ≠ ancestor u r t (H ω) m} :=
    (incoming_mass h hr (separation_meas u r t m) u r t).trans (separation_prob h hr u r t m)
  have hf : (∫⁻ ω, g ω ∂P) ≠ ∞ := by rw [hi]; exact measure_ne_top _ _
  have eq : (fun ω => (g ω).toReal) =ᵐ[P] F := by
    filter_upwards [separation_size h hr u r t m] with ω he
    exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_natCast _)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm hf).congr eq,?_⟩
  rw [← integral_congr_ae eq,integral_toReal hm (ae_lt_top' hm hf),hi]
  rfl

end TetrominoDeposition.Cell
