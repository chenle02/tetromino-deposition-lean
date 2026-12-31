module

public import TetrominoDeposition.Cell.FixedMeetLower.Sample
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

open Endgame

lemma finite_bound (hc : MarkedClocks α P N B) (s : Time) (m : ℕ) (a : ℝ) (k : ℕ) :
    P.real (sample s k N B ⁻¹' joint s m a k) ≤
      P.real {ω | a < height (N ω) (B ω) s 0 0} *
      P.real {ω | a < height (N ω) (B ω) s m 0} := by
  let X := sample s k N B
  have hm : Measurable X := sample_meas hc s k
  let μ := fun i => P.map (fun ω => X ω i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp hm).aemeasurable).mpr inferInstance
  have he : P.map X = Measure.pi μ :=
    (sample_indep hc s k).map_fun_eq_pi_map (fun _ => hm.eval.aemeasurable)
  have law (D : Set (Index k → Bool)) : P.real (X ⁻¹' D) = (Measure.pi μ).real D := by
    rw [← he,measureReal_def,measureReal_def,Measure.map_apply hm (to_countable _).measurableSet]
  have bound (y : ℤ) : (Measure.pi μ).real (Marginal s k y a) ≤
      P.real {ω | a < height (N ω) (B ω) s y 0} := by
    rw [← law]
    apply real_event_le
    filter_upwards [(depth_and_good hc.1).2] with ω hn h
    exact h (N ω) (B ω) hn rfl
  have hb := (certificateComparison (Index k) Bool (fun _ => Bool) μ true (family s m a k)
    (fun _ h => h.1)).2.1 (fun j => Marginal s k (site m j) a) (fun _ h => h.2)
  rw [Fintype.prod_bool] at hb
  rw [law]
  refine le_trans ?_ (mul_le_mul (bound 0) (bound m) measureReal_nonneg measureReal_nonneg)
  simp only [measureReal_def,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hb

lemma joint_bound (hc : MarkedClocks α P N B) (s : Time) (m : ℕ) (a : ℝ) :
    let H := fun y ω => height (N ω) (B ω) s y 0
    let M := fun y => {ω | missed .start y (((m:ℝ)-1)/2) (N ω) (B ω) s 0}
    P.real {ω | a < H 0 ω ∧ a < H m ω} ≤
      P.real {ω | a < H 0 ω} * P.real {ω | a < H m ω} + (P.real (M 0) + P.real (M m)) := by
  intro H M
  let D := fun k => sample s k N B ⁻¹' joint s m a k
  let E := {ω | ∀ᶠ k in atTop, ω ∈ D k}
  have hb := (limit_bound (P:=P) E D _
    (fun k => sample_meas hc s k (to_countable _).measurableSet)
    (fun k _ => finite_bound hc s m a k) (Eventually.of_forall fun _ => Iff.rfl)).2
  refine le_trans (b := P.real (E ∪ (M 0 ∪ M m))) (real_event_le ?_)
    ((measureReal_union_le _ _).trans (add_le_add hb (measureReal_union_le _ _)))
  filter_upwards [(depth_and_good hc.1).2] with ω hn h
  by_cases he : ω ∈ M 0 ∪ M m
  · exact .inr he
  obtain ⟨S,U,hS,hU,hd⟩ := pair hn m h.1 h.2 (fun hx => he (.inl hx)) (fun hx => he (.inr hx))
  exact .inl (eventually_joint hn hS hU hd)

end TetrominoDeposition.Cell.MeetBound
