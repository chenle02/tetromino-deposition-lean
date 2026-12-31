/-
Le Chen. Confined one-cell paths on a line, a ring and its duplicated lift. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.LocalCut
public import TetrominoDeposition.Ring.Lift.Duplicate

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Lift

/-- On an injectively projected interval with the same marked clocks, a
backward path has the same attainable lifts x and y, total reward q and
visited set V in all three descriptions. The chronological word for (s,t]
omits the launches through s. Identity layers do not change V. -/
def ConfinedTransfer : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L →
    ∀ (m n : Counts) (r b : Cell.Bits), regular m → regular n →
    ∀ a d : ℤ, InjOn (fun z : ℤ => (z : ZMod L)) (Icc a d) →
      (∀ z ∈ Icc a d, SameSite L m r n b z) →
    ∀ s t : Time, s ≤ t →
    ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ Icc a d →
      let w := (word L m r t).drop (total (sites L m) s)
      let line := ∃ cs, Route n (Cell.marks b) s x (Ioc s t) cs y q ∧
        V = seen x (visits x cs)
      let small := ∃ zs, Walk w.reverse x zs y q ∧ V = seen x zs
      let large := ∃ zs, Walk (doubled w).reverse x zs y q ∧ V = seen x zs
      (line ↔ small) ∧ (line ↔ large)

end TetrominoDeposition.Ring
