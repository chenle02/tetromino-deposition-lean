/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ProfileChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

lemma choice_induction (hn : good n) (hsr : s ≤ r) {a : ℝ}
    (hy : Answer realStep n (marks b) r (flow realStep n (marks b) s h r) y w a)
    (hw : w ⊆ Ioc r T) (hsub : ∀ i ∈ w, Ioo r i ⊆ w) :
    bestBranch n b (bestParents n b s T h stay R) stay R r
      (flow realStep n (marks b) s h r) y w a := by
  have hc := parents_legal n b s T h stay R
  induction hy with
  | leaf no =>
    exact branch_leaf hn hc ⟨T,fun _ hv => (hw hv).2⟩
      (fun i hv => ⟨(hw hv).1,hsub i hv⟩) no
  | @node y w u i g l f child ih =>
    have eq : y = i := by
      have hh := l.hit
      rwa [←l.fire.2,marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hh
    subst i
    have hg : cell (b (y,leftLim (n y) u)) = g := l.fire.2
    subst g
    rw [sub_self]
    refine branch_node hn hc ⟨T,fun _ hv => (hw hv).2⟩
      (fun i hv => ⟨(hw hv).1,hsub i hv⟩) l child (fun c h' =>
        ih c h' (fun _ hv => ⟨hv.1,hv.2.le.trans (hw l.mem).2⟩)
          (fun _ hx _ hv => ⟨hv.1,hv.2.trans hx.2⟩)) ?_
    rw [current_choice hn.1 l.fire.1 (hw l.mem).2]
    apply move_ranked
    intro c h'
    exact earlier_score hn hsr (hw l.mem).1 (child c h')

end TetrominoDeposition.Cell
