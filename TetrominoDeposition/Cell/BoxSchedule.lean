/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordDualityTarget
public import TetrominoDeposition.Cell.BoxOrder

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

def activeSlots (Λ : Finset ℤ) (s t : Time) (n : Counts) : Finset Key :=
  Λ.biUnion fun i => (Finset.Ico (n i s) (n i t)).image (Prod.mk i)

lemma mem_activeSlots :
    z ∈ activeSlots Λ s t n ↔ z.1 ∈ Λ ∧ n z.1 s ≤ z.2 ∧ z.2 < n z.1 t := by
  rcases z with ⟨i,k⟩
  simp [activeSlots]

lemma schedule.unique {D : List Key} (g : schedule n Λ s t J) (g' : schedule n Λ s t D) :
    J = D := by
  have e : J.reverse = D.reverse := time_lt_unique (stamp n t)
    (List.pairwise_reverse.mpr g.2) (List.pairwise_reverse.mpr g'.2)
    (by intro z; simp only [List.mem_reverse,g.1 z,g'.1 z])
  exact List.reverse_injective e

lemma schedule_exists (hn : regular n) (s t : Time) (Λ : Finset ℤ) :
    ∃! J, schedule n Λ s t J := by
  have hi : InjOn (stamp n t) (activeSlots Λ s t n) := by
    intro a ha b hb
    exact stamp_injective hn (mem_activeSlots.mp ha).2.2 (mem_activeSlots.mp hb).2.2
  obtain ⟨J,he,hp⟩ := time_lt_sorted _ _ hi
  have g : schedule n Λ s t J.reverse :=
    ⟨fun z => List.mem_reverse.trans ((he z).trans mem_activeSlots),List.pairwise_reverse.mpr hp⟩
  exact ⟨_,g,fun _ h => h.unique g⟩

lemma schedule.valid (g : schedule n Λ s t J) (hn : regular n) (hz : z ∈ J) :
    let v := Graphical.stamp n t z
    v ∈ Ioc s t ∧ ring n z.1 v ∧ slotAt n z.1 v = z := by
  obtain ⟨_,ha,hb⟩ := (g.1 z).mp hz
  obtain ⟨hr,he⟩ := arrival_spec hn hb
  exact ⟨⟨before_arrival hn hb ha,arrival_horizon _ _ _ _⟩,hr,Prod.ext rfl he⟩

end Competition

end TetrominoDeposition.Cell
