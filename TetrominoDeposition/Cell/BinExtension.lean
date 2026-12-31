module

public import TetrominoDeposition.Cell.InsertClosure
public import TetrominoDeposition.Cell.AssociationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

/-- The insertion identity restricted to a bin, for an arbitrary
measurable event, without any finite observation condition. -/
lemma arbitrary_bin (h : MarkedClocks α P N B) (p : Tag)
    (hm : MeasurableSet D) {a b : Time} (hab : a ≤ b) :
    binMass P (clocksOf N B) D p a b = (intensity α p.2 : ℝ≥0∞) *
      ∫⁻ u in Ioc (a:ℝ) (b:ℝ), extraMean P (clocksOf N B) D p u := by
  have e (t : Time) :
      planted P (clocksOf N B) p t (intensity α p.2) (D ×ˢ Iic t) =
        binMass P (clocksOf N B) D p 0 t := by
    rw [insertion_measure h, distinguished_Iic h p t t hm, min_self]
    rfl
  have f (t : Time) :
      binMass P (clocksOf N B) D p 0 t = (intensity α p.2 : ℝ≥0∞) *
        ∫⁻ u in Ioc (0:ℝ) (t:ℝ), extraMean P (clocksOf N B) D p u := by
    rw [← e, planted_Iic (clocks_meas h) _ _ _ _ hm, min_self]
  have hf : binMass P (clocksOf N B) D p 0 a ≠ ∞ := by
    rw [← e]
    exact measure_ne_top _ _
  have hd : Disjoint (Ioc (0:ℝ) (a:ℝ)) (Ioc (a:ℝ) (b:ℝ)) :=
    Set.disjoint_left.mpr fun _ x y => x.2.not_gt y.1
  rw [← ENNReal.add_right_inj hf, ← binMass_add h p hm (a := 0) bot_le hab, f b, f a,
    ← Ioc_union_Ioc_eq_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hab),
    lintegral_union measurableSet_Ioc hd,mul_add]

end TetrominoDeposition.Cell
