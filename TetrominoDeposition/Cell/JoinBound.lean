module

public import TetrominoDeposition.Cell.AtomError
public import TetrominoDeposition.Cell.AtomProduct
public import TetrominoDeposition.Cell.AtomOrder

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

open scoped symmDiff

variable (g : Bins ι) {X : Ω → ClockField} {A C : Set ClockField}

variable [Fintype ι]

lemma Bins.to_join (h : MarkedClocks α P N B) (hm : MeasurableSet D)
    (hd : MonotoneByInsertion P α (clocksOf N B) true D)
    (x y : ι → ℕ) (hxy : x ≤ y) :
    let m := g.massReal P (clocksOf N B)
    m D x * m univ y ≤ m D y * m univ x := by
  dsimp only
  rw [g.total,g.total]
  exact atomOrder h D hm hd ι g x y hxy

lemma Bins.join_bound (h : MarkedClocks α P N B) (ma : MeasurableSet A) (mc : MeasurableSet C)
    (ha : MonotoneByInsertion P α (clocksOf N B) true A)
    (hc : MonotoneByInsertion P α (clocksOf N B) true C)
    (V : Set (ι → ℕ)) (x y : ι → ℕ) :
    let m := g.massReal P (clocksOf N B)
    m A x * m C y ≤ m univ (x ⊓ y) *
      (m (A ∩ C) (x ⊔ y) + m ((g.counts ⁻¹' V) ∆ A) (x ⊔ y)) :=
  compare_join (g.nonneg _ _) (g.nonneg _ _) (g.nonneg _ _) (g.nonneg _ _)
    (g.nonneg _ _) (g.nonneg _ _) (add_nonneg (g.nonneg _ _) (g.nonneg _ _))
    (g.le_total A x) (g.le_total C y) (g.modular h x y)
    (g.to_join h ma ha _ _ le_sup_left) (g.to_join h mc hc _ _ le_sup_right)
    (g.local_error V _)

end TetrominoDeposition.Cell
