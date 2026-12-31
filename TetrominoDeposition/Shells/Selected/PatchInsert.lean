/-
Le Chen. Regularity and the exact jump identity after insertion at a quiet time. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchQuiet
public import TetrominoDeposition.Shells.Selected.PatchAddMarks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Time ring)
open Cell (Tag ClockField storeField insertAt)

lemma quiet_insert {X : ClockField} (h : GoodHalf (storeField X)) {u : Time} (hu : 0 < u)
    (hq : ∀ z, ¬ HalfJump (storeField X) u z) (p : Tag) :
    GoodHalf (storeField (insertAt p u X)) ∧
      ∀ t z, HalfJump (storeField (insertAt p u X)) t z ↔
        HalfJump (storeField X) t z ∨ (t = u ∧ z = p) := by
  obtain ⟨n,b,hn,he⟩ := h
  have hx : X = Cell.fieldOf n b := by
    funext z t
    exact Int.ofNat_inj.mp (congrFun (congrFun he z) t)
  subst X
  have hq' : ∀ i, ¬ ring n i u := by
    intro i hi
    let z := (i,b (i,leftLim (n i) u))
    exact hq z ((patch_jump hn b u z).mpr ⟨hi,rfl⟩)
  exact ⟨⟨_,_,addPoint_regular hn hu hq' p.1,congrArg storeField (addBits_field hn b p u)⟩,
    addBits_jump hn b p hu⟩

end TetrominoDeposition.Shells.Selected
