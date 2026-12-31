/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.EdgeAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {s t : Time} {x y a b : ℤ}
  {f g h : Profile ℝ} {w : Window} {k l : ℕ} {u v : ℝ}

def oldEdges (s : Time) (X : ScoreField) (z : ℤ) :=
  |bond X (initialWindow s) 0 z|

def changedEdges (s t : Time) (X : ScoreField) (z : ℤ) :=
  |bond X (initialWindow (s+t)) 0 z - bond X (moveWindow s (initialWindow t)) 0 z|

lemma bond_meas (w : Window) (u : ℝ) (z : ℤ) :
    Measurable fun X => bond X w u z := by unfold bond; fun_prop

lemma old_meas (s : Time) : Measurable (oldEdges s) :=
  measurable_pi_iff.mpr fun _ => continuous_abs.measurable.comp (bond_meas _ _ _)

lemma changed_meas (s t : Time) : Measurable (changedEdges s t) :=
  measurable_pi_iff.mpr fun _ => continuous_abs.measurable.comp
    ((bond_meas _ _ _).sub (bond_meas _ _ _))

lemma flat_window (hn : good n) (m : Marks) (w : Window) (x : ℤ) :
    (scores n m x w .output 0).1 = flow realStep n m w.val.1 0 w.val.2 x := by
  change lineScore n m x w .output 0 = _
  rw [lineScore,incoming_eq]
  simpa only [zero_mul,sub_zero,show (fun _ : ℤ => (0:ℝ)) = (0 : Profile ℝ) from rfl]
    using (tilted_incoming (s:=w.val.1) (t:=w.val.2) (b:=m) (y:=x)
    hn w.property 0).csSup_eq

lemma age_interval (hn : good n) (hd : exactDepth n) (m : Marks) (k : ℕ) (s t : Time) :
    let l := padding k (initialWindow t) (resumeAt s (n,m))
    let X := scores n m
    variationSum k (changedEdges s t X) ≤ variationSum (k+l) (oldEdges s X) := by
  have he : padding k (initialWindow t) (resumeAt s (n,m)) =
      padding k (spanWindow s t) (n,m) := by
    simp only [padding,radius_move hn,move_initial]
  obtain ⟨hl,hr⟩ := padding_spec hn hd m (spanWindow s t) k
  have hc := edge_contraction hn hl hr (flow realStep n m 0 0 s) 0
  have hf := (flow_evolves reads_real hn m).2.1 0 s (s+t) bot_le le_self_add 0
  simp only [he,variationSum,changedEdges,oldEdges,bond,move_initial,flat_window hn]
  simp only [initialWindow,spanWindow,hf,Pi.sub_apply,Pi.zero_apply,add_zero,sub_zero,edgeSum] at hc ⊢
  refine le_trans (le_of_eq ?_) hc
  exact Finset.sum_congr rfl fun i _ => congrArg abs (by ring)

end TetrominoDeposition.Cell
