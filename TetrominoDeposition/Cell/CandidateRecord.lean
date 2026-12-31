/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.PairCounts
public import TetrominoDeposition.Cell.PriorityLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

omit [IsProbabilityMeasure P] in
lemma iid_bits_map {ρ : unitInterval} {A : Ω → Bits}
    (ma : Measurable A) (hi : iIndepFun (fun j ω => A ω j) P)
    (hl : ∀ j, HasLaw (fun ω => A ω j) (bernoulliMeasure true false ρ) P) :
    P.map A = coinLaw ρ := by
  have e := hi.map_fun_eq_infinitePi_map (fun _ => ma.eval)
  have he : (fun j => P.map (fun ω => A ω j)) =
      (fun _ : ℤ × ℕ => bernoulliMeasure true false ρ) := funext fun j => (hl j).map_eq
  rw [he] at e
  exact e

def historyLaw (μ : Measure Counts) (α β : unitInterval) : Measure ParentHistory :=
  (μ.prod (coinLaw α)).prod (coinLaw β)

lemma parent_map (h : MarkedClocks α P N B) (hr : Priorities β P N B R) :
    P.map (parentRecord N B R) = historyLaw (P.map N) α β := by
  unfold parentRecord historyLaw
  rw [hr.2.1.map_prod_eq_prod_map_map (h.1.1.prodMk h.2.1).aemeasurable hr.1.aemeasurable,
    h.2.2.1.map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable,
    iid_bits_map h.2.1 h.2.2.2.1 h.2.2.2.2,iid_bits_map hr.1 hr.2.2.1 hr.2.2.2]

end TetrominoDeposition.Cell
