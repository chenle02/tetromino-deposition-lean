module

public import TetrominoDeposition.Cell.OpenBin
public import TetrominoDeposition.Cell.PointLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Split an interval at each observed time strictly inside it. Each
split is disjoint and puts the cut in the interval on the left. -/
lemma insertion_interval (h : MarkedClocks α P N B) (p : Tag)
    {D : Set ClockField} (hm : MeasurableSet D) {s : Finset Time} (hs : Sees s D)
    {a b : Time} (hab : a ≤ b) :
    binMass P (clocksOf N B) D p a b = (intensity α p.2 : ℝ≥0∞) *
      ∫⁻ u in Ioc (a:ℝ) (b:ℝ), extraMean P (clocksOf N B) D p u := by
  suffices aux : ∀ l : Finset Time, ∀ a b : Time, a ≤ b →
      (∀ t ∈ s, t ∈ Ioo a b → t ∈ l) →
      binMass P (clocksOf N B) D p a b = (intensity α p.2 : ℝ≥0∞) *
        ∫⁻ u in Ioc (a:ℝ) (b:ℝ), extraMean P (clocksOf N B) D p u from
    aux s a b hab (fun _ ht _ => ht)
  intro l
  induction l using Finset.induction_on with
  | empty =>
    intro a b hab hl
    exact insertion_open h p hm hs hab fun t ht hm => Finset.notMem_empty t (hl t ht hm)
  | @insert c l _ ih =>
    intro a b hab hl
    by_cases hc : c ∈ Ioo a b
    · have left : ∀ t ∈ s, t ∈ Ioo a c → t ∈ l :=
        fun t ht hu => (Finset.mem_insert.mp
          (hl t ht ⟨hu.1,hu.2.trans hc.2⟩)).resolve_left hu.2.ne
      have right : ∀ t ∈ s, t ∈ Ioo c b → t ∈ l :=
        fun t ht hu => (Finset.mem_insert.mp
          (hl t ht ⟨hc.1.trans hu.1,hu.2⟩)).resolve_left hu.1.ne'
      have hd : Disjoint (Ioc (a:ℝ) (c:ℝ)) (Ioc (c:ℝ) (b:ℝ)) :=
        Set.disjoint_left.mpr fun _ x y => x.2.not_gt y.1
      rw [binMass_add h p hm hc.1.le hc.2.le,ih a c hc.1.le left, ih c b hc.2.le right,
        ← Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr hc.1.le) (NNReal.coe_le_coe.mpr hc.2.le),
        lintegral_union measurableSet_Ioc hd,mul_add]
    · refine ih a b hab fun t ht hu => (Finset.mem_insert.mp (hl t ht hu)).resolve_left ?_
      exact fun e => hc (e ▸ hu)

lemma cylinder_Iic (h : MarkedClocks α P N B) (p : Tag) (T t : Time)
    {D : Set ClockField} (hm : MeasurableSet D) {s : Finset Time} (hs : Sees s D) :
    planted P (clocksOf N B) p T (intensity α p.2) (D ×ˢ Iic t) =
      distinguished P (clocksOf N B) p T (D ×ˢ Iic t) := by
  rw [planted_Iic (clocks_meas h) _ _ _ _ hm,distinguished_Iic h p T t hm]
  exact (insertion_interval h p hm hs (a := 0) (b := min t T) bot_le).symm

end TetrominoDeposition.Cell
