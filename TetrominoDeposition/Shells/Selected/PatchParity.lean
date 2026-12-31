/-
Le Chen. Which source supplies each jump after the exchanges. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Cell (RecordZ)

open scoped Classical in
lemma safe_chain {x y : RecordZ} (h : SafePair x y) (bs : List PatchCut) :
    let q := patchChain bs (x,y)
    SafePair q.1 q.2 ∧
      (∀ t z, HalfJump q.1 t z ↔
        if patchFlip t z.1 bs then HalfJump y t z else HalfJump x t z) ∧
      (∀ t z, HalfJump q.2 t z ↔
        if patchFlip t z.1 bs then HalfJump x t z else HalfJump y t z) := by
  induction bs with
  | nil =>
    refine ⟨h,?_,?_⟩ <;> intro t z <;>
      rw [ite_eq_right (show ¬ patchFlip t z.1 [] from id)] <;> rfl
  | cons b bs ih =>
    obtain ⟨hs,hx,hy⟩ := ih
    obtain ⟨hs',hx',hy'⟩ := safe_halfSwap hs b
    refine ⟨hs',?_,?_⟩
    · intro t z
      refine (hx' t z).trans ?_
      by_cases ht : t ≤ b z.1 <;> by_cases hh : patchFlip t z.1 bs <;>
        simp [patchFlip,ht,hh,hx t z,hy t z]
    · intro t z
      refine (hy' t z).trans ?_
      by_cases ht : t ≤ b z.1 <;> by_cases hh : patchFlip t z.1 bs <;>
        simp [patchFlip,ht,hh,hx t z,hy t z]

end TetrominoDeposition.Shells.Selected
