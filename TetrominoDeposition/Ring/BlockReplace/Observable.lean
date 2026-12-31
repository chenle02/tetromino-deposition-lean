/-
Le Chen. Reading a comparison from the two outside words. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Target

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Ring.BlockReplace

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {a w u : Ω → List (Letter L)}

/-- This map on the outside pair alone can be used against an
independent middle word. -/
lemma proxy_meas (z : Option (ZMod L)) (c : ℝ) :
    Measurable (fun p : List (Letter L) × List (Letter L) => proxy z c p.1 p.2) :=
  measurable_of_countable _

lemma height_meas (z : Option (ZMod L)) (ha : Measurable a) (hw : Measurable w)
    (hu : Measurable u) :
    Measurable (fun ω => BlockReplace.height z (a ω) (w ω) (u ω)) :=
  (measurable_of_countable (fun p : List (Letter L) × List (Letter L) × List (Letter L) =>
    BlockReplace.height z p.1 p.2.1 p.2.2)).comp (ha.prodMk (hw.prodMk hu))

end TetrominoDeposition.Ring.BlockReplace
