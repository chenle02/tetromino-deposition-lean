/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ScheduledWindow
public import TetrominoDeposition.Cell.Rule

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

lemma ListsWindow.first (g : ListsWindow n Λ s t w (z :: J)) :
    stamp n t z ∈ w := (g.valid _ List.mem_cons_self).1

lemma ListsWindow.tail (g : ListsWindow n Λ s t w (z :: J)) (hn : regular n) :
    ListsWindow n Λ s t (Ioo s (stamp n t z)) J := by
  have he := g.down _ g.first
  obtain ⟨hp,ht⟩ := List.pairwise_cons.mp g.ordered
  refine ⟨he.trans g.sub,fun v hv _ hu => ⟨hu.1,hu.2.trans hv.2⟩,ht,?_,?_⟩
  · intro d hd
    obtain ⟨hu,hv⟩ := g.valid d (List.mem_cons_of_mem _ hd)
    exact ⟨⟨(g.sub hu).1,hp d hd⟩,hv⟩
  · intro i u hu hr
    rcases List.mem_cons.mp (g.full i u (he hu) hr) with h|h
    · have ht := g.time hn (he hu) hr
      rw [h] at ht
      exact False.elim (hu.2.ne ht.symm)
    exact h

lemma ListsWindow.last (g : ListsWindow n Λ s t w (z :: J)) (hn : regular n) (B : Bits) :
    Last (columns n Λ) (marks B) z.1 w (stamp n t z) z.1 (cell (B z)) := by
  obtain ⟨hu,hr,he⟩ := g.valid z List.mem_cons_self
  obtain ⟨hr',hi⟩ := (columns_ring hn).mp hr
  refine ⟨hu,(fires_columns n hi _ _ _).mp ⟨hr',?_⟩,?_,?_⟩
  · exact congrArg (marks B) he
  · simp [(cell_data _).1]
  · intro v hv hc
    exact (g.upper hn hv (cover_iff.mp hc)).elim (fun h => h.2.le) le_of_lt

lemma ListsWindow.same (g : ListsWindow n Λ s t w (z :: J)) (hn : regular n)
    (h : i ≠ z.1) (hc : cover (columns n Λ) (marks B) i u) :
    u ∈ Ioo s (stamp n t z) ↔ u ∈ w := by
  refine ⟨fun hu => g.down _ g.first hu,fun hu => ⟨(g.sub hu).1,?_⟩⟩
  exact (g.upper hn hu (cover_iff.mp hc)).resolve_left fun he => h he.1

end Competition

end TetrominoDeposition.Cell
