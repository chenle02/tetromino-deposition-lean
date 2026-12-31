/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoxColumns
public import TetrominoDeposition.Cell.BoxSchedule

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z : Board} {h : Profile ℝ} {i j y : ℤ} {v a : ℝ} {e : Bool}
  {n : Counts} {B : Bits} {Λ : Finset ℤ} {s t u : Time}
  {z : Key} {J : List Key} {w : Set Time}

/-- Track only the launches inside an arbitrary subinterval of (s,t].
All arrival times still use t as the outer horizon. -/
structure ListsWindow (n : Counts) (Λ : Finset ℤ) (s t : Time) (w : Set Time)
    (J : List Key) : Prop where
  sub : w ⊆ Ioc s t
  down : ∀ v ∈ w, Ioo s v ⊆ w
  ordered : J.Pairwise fun z d => stamp n t d < stamp n t z
  valid : ∀ z ∈ J, stamp n t z ∈ w ∧ ring (columns n Λ) z.1 (stamp n t z) ∧
    slotAt n z.1 (stamp n t z) = z
  full : ∀ (i : ℤ) (v : Time), v ∈ w → ring (columns n Λ) i v → slotAt n i v ∈ J

lemma schedule.window (g : schedule n Λ s t J) (hn : regular n) :
    ListsWindow n Λ s t (Ioc s t) J := by
  refine ⟨Subset.refl _,fun v hv _ hu => ⟨hu.1,hu.2.le.trans hv.2⟩,g.2,?_,?_⟩
  · intro z hz
    obtain ⟨hv,hr,he⟩ := g.valid hn hz
    exact ⟨hv,(columns_ring hn).mpr ⟨hr,((g.1 z).mp hz).1⟩,he⟩
  · intro i v hv hr
    obtain ⟨hr,hi⟩ := (columns_ring hn).mp hr
    exact (g.1 _).mpr ⟨hi,(hn i).2.1.le_leftLim hv.1,(arrival_of_ring hn hr hv.2).1⟩

lemma ListsWindow.time (g : ListsWindow n Λ s t w J) (hn : regular n) (hu : u ∈ w)
    (hr : ring (columns n Λ) i u) :
    stamp n t (slotAt n i u) = u :=
  (arrival_of_ring hn ((columns_ring hn).mp hr).1 (g.sub hu).2).2

lemma ListsWindow.upper (g : ListsWindow n Λ s t w (z :: J)) (hn : regular n) (hu : u ∈ w)
    (hr : ring (columns n Λ) i u) :
    (i = z.1 ∧ u = stamp n t z) ∨ u < stamp n t z := by
  have he := g.time hn hu hr
  rcases List.mem_cons.mp (g.full _ _ hu hr) with h|h
  · rw [h] at he
    exact Or.inl ⟨congrArg Prod.fst h,he.symm⟩
  · exact Or.inr (he.symm.trans_lt ((List.pairwise_cons.mp g.ordered).1 _ h))

end Competition

end TetrominoDeposition.Cell
