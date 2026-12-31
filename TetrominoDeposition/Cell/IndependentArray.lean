module

public import TetrominoDeposition.Cell.SeparateRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Independence within rows and between whole rows yields joint
independence indexed by the Cartesian product. -/
lemma independent_array {X : I → J → Ω → E} (mx : ∀ i j, Measurable (X i j))
    (rows : iIndepFun (fun i ω j => X i j ω) P)
    (cols : ∀ i, iIndepFun (X i) P) :
    iIndepFun (fun p : I × J => X p.1 p.2) P := by
  let μ i j := P.map (X i j)
  let e := (MeasurableEquiv.curry I J E).symm
  have m : ∀ i, Measurable (fun ω j => X i j ω) := fun i => Measurable.of_eval (mx i)
  have h : P.map (fun ω i j => X i j ω) =
      Measure.infinitePi (fun i => Measure.infinitePi (μ i)) := by
    rw [rows.map_fun_eq_infinitePi_map m]
    exact congrArg Measure.infinitePi
      (funext fun i => (cols i).map_fun_eq_infinitePi_map (mx i))
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun p : I × J => mx p.1 p.2).2 ?_
  change P.map (e ∘ (fun ω i j => X i j ω)) = _
  rw [← Measure.map_map e.measurable (Measurable.of_eval m),h]
  exact Measure.infinitePi_map_curry_symm μ

end TetrominoDeposition.Cell
