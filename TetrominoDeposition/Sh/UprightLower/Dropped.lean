/- Le Chen. I6. Adapted from Sh/Lower/Dropped. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Boundary
public import TetrominoDeposition.Sh.UprightLower.Brush

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

variable {Y : Pair} {k i j : ℤ} {s : ℝ}

lemma right_strict (ho : Ordered Y k) (hr : Y.right (k+1) = (s:Value)) :
    Y.left (k+1) < Y.right (k+1) := by
  rcases ho.2 (k+1) (by omega) with h|h
  · rw [h,hr]
    exact WithBot.bot_lt_coe _
  · exact h

lemma Boundary.cut (g : Boundary Y k i j s) (ho : Ordered Y k) :
    MoveSearch.nextCut (3/4) (Cell.Competition.score Y) k i true = j := by
  have he : Cell.Competition.score Y k = Y.left k := max_eq_left (ho.1 k le_rfl)
  have he' : ((s-3/4 : ℝ):Value) + ((3/4:ℝ):Value) = (s:Value) := by
    rw [← WithBot.coe_add, sub_add_cancel]
  rcases g with ⟨hi,hj,hl,hr⟩ | ⟨hi,hj,hl,hr⟩ <;> subst i j
  · have hR : Cell.Competition.score Y (k+1) = Y.right (k+1) :=
      max_eq_right (right_strict ho hr).le
    unfold MoveSearch.nextCut
    rw [ite_eq_left ⟨rfl,rfl,by rw [he,hl];exact WithBot.coe_ne_bot,
      by rw [hR,hr,he,hl,he']⟩]
  · have hR : Cell.Competition.score Y (k+1) = Y.right (k+1) :=
      max_eq_right (right_strict ho hr).le
    unfold MoveSearch.nextCut
    rw [ite_eq_right (fun h => by omega),ite_eq_right (fun h => ?_)]
    rw [hR,hr,he,hl,he'] at h
    exact lt_irrefl _ h.2.2

variable {U V : List Letter} {y a : ℤ} {e : Bool}

lemma turn_dropped (hd : MoveDuality) (hg : MoveGain) (hy : 1 ≤ y)
    (ht : turned y a U (i,e) V) (ha : flatTie y a (U ++ (i,e)::V)) :
    let c := (contest y (price a) U).cut
    let c' := (contest y (price a) (U ++ [(i,e)])).cut
    e = true ∧ (i = c ∨ i = c+1) ∧ (c' = c ∨ c' = c+1) ∧ brush y a U V := by
  intro c c'
  obtain ⟨rfl,j,g,_⟩ := switch_info hd hg hy ht ha
  let p := contest y (price a) U
  let x := read (U ++ (i,true)::V) 0
  have ho := contest_order hg hy (price a) U
  have hj : c' = j := by
    unfold c'
    rw [contest_last]
    exact g.cut ho
  have hw := win_prefix hd ha
  have ub (l : ℤ) :
      Cell.Competition.score p.original l + (read V l:Value) ≤ (x:Value) := by
    have hm : read V l ≤ read ((i,true)::V) l := by
      change _ ≤ MoveSearch.readRow (3/4) (i,true) (read V) l
      simp only [MoveSearch.readRow,ite_true]
      split
      · subst l
        exact le_max_of_le_left (le_add_of_nonneg_right zero_le_one)
      · exact le_rfl
    refine (add_le_add le_rfl (WithBot.coe_le_coe.mpr hm)).trans ?_
    unfold Cell.Competition.score
    rcases max_choice (p.original.left l) (p.original.right l) with eq|eq <;> rw [eq]
    · exact evaluates_le hw.1 l
    · exact evaluates_le hw.2 l
  refine ⟨rfl,?_,?_,?_⟩
  · exact g.imp And.left And.left
  · rw [hj]
    exact (g.imp (fun z => z.2.1) (fun z => z.2.1)).symm
  · rcases g with ⟨_,rfl,hl,hr⟩|⟨_,rfl,hl,hr⟩
    · refine ⟨_,_,hl,ho.1 _ le_rfl,hr,right_strict ho hr,?_,fun l =>
        (ub l).trans (WithBot.coe_le_coe.mpr (le_max_of_le_right ?_))⟩
      · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
      · rw [sub_add_cancel]
    · refine ⟨_,_,hl,ho.1 _ le_rfl,hr,right_strict ho hr,?_,fun l =>
        (ub l).trans (WithBot.coe_le_coe.mpr (le_max_of_le_left ?_))⟩
      · rw [sub_sub_cancel,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
      · rw [sub_add_cancel]

end TetrominoDeposition.Sh.Upright.Ties
