/-
Le Chen. The block test and every earlier observation are prefix events. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.FreshTarget
public import TetrominoDeposition.Ring.StationaryStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

theorem freshAfterBlock.{u} : FreshAfterBlock.{u} := by
  intro L _ μ _ S _ P _ Z h g k D E mE
  let n := (k+1)*(2*L)
  let B : Fin (2*L) → Fin n := fun i =>
    ⟨k*(2*L)+i.val,by dsimp only [n]; rw [Nat.add_mul k 1,one_mul]; exact Nat.add_lt_add_left i.isLt _⟩
  let T := {v : Fin n → Letter L | List.ofFn (v ∘ B) = resetWord L g ∧ v ∈ D}
  have he := (h.strip n).measure_inter_preimage_eq_mul T E (to_countable T).measurableSet mE
  rw [← Measure.map_apply (h.later n).1 mE,(h.later n).stream.map_eq] at he
  exact he

end TetrominoDeposition.Ring
