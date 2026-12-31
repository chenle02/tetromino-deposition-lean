/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.EarlierSchedule
public import TetrominoDeposition.Cell.WordRow
public import TetrominoDeposition.Graphical.Reader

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

lemma ListsWindow.answer (g : ListsWindow n Λ s t w J) (hn : regular n)
    (B : Bits) (h : Profile ℝ) (i : ℤ) :
    Answer realStep (columns n Λ) (marks B) s h i w
      ((letters B J).foldr readRow h i) := by
  induction J generalizing w i with
  | nil =>
    apply Answer.leaf
    intro u hu hc
    exact List.not_mem_nil (g.full _ _ hu (cover_iff.mp hc))
  | cons z J ih =>
    have ht := ih (g.tail hn)
    let v := (letters B J).foldr readRow h
    change Answer _ _ _ _ _ _ _ (readRow (z.1,B z) v i)
    by_cases he : i = z.1
    · subst i
      have ha := Answer.node (F:=realStep) (s:=s) (h:=h)
        (g.last hn B) (fun c => v (z.1+c)) (fun c _ => ht (z.1+c))
      rw [sub_self,real_at_launch] at ha
      exact ha
    · rw [show readRow (z.1,B z) v i = v i from ite_eq_right he]
      exact (ht i).window (fun _ => g.same hn he)

lemma schedule.flow_eq (g : schedule n Λ s t J) (hn : good n) (B : Bits) (h : Profile ℝ) :
    (letters B J).foldr readRow h = flow realStep (columns n Λ) (marks B) s h t := by
  funext i
  exact (((g.window hn.1).answer hn.1 B h i).flow_eq reads_real (columns_good hn _).1).symm

end Competition

end TetrominoDeposition.Cell
