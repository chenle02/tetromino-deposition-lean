/-
Le Chen. Transport the median test and the level by equality in law. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesWidth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {F : Ω → ℝ} {G : Ω' → ℝ}
  {m z q π S C r A : ℝ} {b : Bool} {B : ℝ → ℝ}

lemma median (h : IdentDistrib F G P Q) (hm : isMedian Q G m) : isMedian P F m := by
  exact ⟨hm.1.trans_eq (congrArg ENNReal.toReal (h.measure_mem_eq
    (measurableSet_Iic (a:=m)))).symm,hm.2.trans_eq (congrArg ENNReal.toReal
      (h.measure_mem_eq (measurableSet_Ici (a:=m)))).symm⟩

lemma failure (h : IdentDistrib F G P Q)
    (hf : ∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(Q.real {f | x < |G f-m|})^(1/q)/B x) :
    ∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(P.real {f | x < |F f-m|})^(1/q)/B x := by
  obtain ⟨x,hx,hh⟩ := hf
  have hm : MeasurableSet {y : ℝ | x < |y-m|} := measurableSet_lt measurable_const (by fun_prop)
  have he : P.real {f | x < |F f-m|} = Q.real {f | x < |G f-m|} :=
    congrArg ENNReal.toReal (h.measure_mem_eq hm)
  exact ⟨x,hx,by rw [he];exact hh⟩

lemma level (h : IdentDistrib F G P Q) (hl : rampLevel P F B b m z q r A C S) :
    rampLevel Q G B b m z q r A C S := by
  have eq (d : Bool) (x : ℝ) : sideMass P F d m x = sideMass Q G d m x :=
    congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_lt measurable_const (side_measurable d m)))
  simp only [rampLevel,sideRatio,eq] at hl
  exact hl

lemma moment [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IdentDistrib F G P Q) (hm : rampMoment P F z q π C S) :
    rampMoment Q G z q π C S := by
  have he : P.real {f | F f = 0} = Q.real {f | G f = 0} :=
    congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_singleton 0))
  refine ⟨h.memLp_snd hm.1,hm.2.1.trans_eq he,hm.2.2.1.trans_eq h.variance_eq,?_⟩
  exact (h.comp (measurable_id.pow_const 2)).integral_eq.symm.trans_le hm.2.2.2

end StripChoices

end TetrominoDeposition.Cell
