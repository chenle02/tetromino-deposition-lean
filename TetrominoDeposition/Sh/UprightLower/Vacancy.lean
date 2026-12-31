/- Le Chen. I6. Adapted from Sh/Lower/Vacancy. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Advance
public import TetrominoDeposition.Sh.UprightLower.Dropped

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

variable {p : Race} {j i d : ℤ} {L : ℕ} {s : ℝ}

lemma vacancy (hb : Boundary p.original p.cut i j s) (ho : Dominates p) :
    (s:Value) ≤ (MoveSearch.send (3/4) p (some i,true)).enlarged.right (j+1) := by
  have hR := ho.2.2.1 (p.cut+1) (by omega)
  rcases hb with ⟨rfl,rfl,_,hr⟩ | ⟨rfl,rfl,_,hr⟩
  · rw [hr] at hR
    exact hR.trans (floor_step _ _ _ _)
  · rw [hr] at hR
    have hi : assign p.cut (some (p.cut+1)) = p.cut+1+1 := ite_eq_right (by omega)
    change _ ≤ MoveSearch.spread (3/4) p.enlarged.right (assign p.cut (some (p.cut+1))) true (p.cut+1)
    rw [hi, MoveSearch.spread, ite_eq_right (by omega), ite_eq_left ⟨rfl,Or.inl (by omega)⟩]
    refine le_max_of_le_right ?_
    calc
      (s:Value) = ((s-3/4:ℝ):Value) + ((3/4:ℝ):Value) := by rw [← WithBot.coe_add,sub_add_cancel]
      _ ≤ _ := add_le_add hR le_rfl

structure Held (p : Race) (j : ℤ) (s : ℝ) : Prop where
  cut : p.cut = j
  near : (s:Value) ≤ p.original.left j
  far : (s:Value) ≤ p.enlarged.right (j+1)

lemma Held.skip {z : Launch} (hv : Held p j s)
    (hz : z.1 ≠ some j ∧ z.1 ≠ some (j+1)) :
    Held (MoveSearch.boxSend (3/4) d L p z) j s := by
  obtain ⟨_|i,e⟩ := z
  · exact ⟨hv.cut,hv.near,hv.far.trans (floor_step _ _ _ _)⟩
  · refine ⟨?_,hv.near.trans (floor_step _ _ _ _),hv.far.trans (floor_step _ _ _ _)⟩
    change MoveSearch.nextCut (3/4) _ p.cut i e = j
    rw [hv.cut,MoveSearch.nextCut,ite_eq_right (fun h => hz.1 (congrArg some h.2.1)),
      ite_eq_right (fun h => hz.2 (congrArg some h.2.1))]

lemma Held.launch (hv : Held p j s) (ho : Dominates p)
    (hlo : d ≤ j+1) (hhi : j ≤ d+L-1) :
    ((s+3/4:ℝ):Value) ≤ Cell.Competition.score
      (MoveSearch.boxSend (3/4) d L p (none,true)).enlarged j := by
  let z := boxAssign d L p.cut none
  change _ ≤ max (MoveSearch.spread (3/4) p.enlarged.left z true j)
    (MoveSearch.spread (3/4) p.enlarged.right z true j)
  have hz : z = j ∨ z = j+1 := by
    unfold z
    rw [boxAssign,hv.cut]
    omega
  rw [WithBot.coe_add]
  rcases hz with hz|hz
  · refine le_max_of_le_left ?_
    rw [hz,MoveSearch.spread,ite_eq_left rfl]
    exact add_le_add (hv.near.trans (ho.2.1 j hv.cut.ge))
      (show ((3/4:ℝ) : Value) ≤ 1 by rw [← WithBot.coe_one,WithBot.coe_le_coe]; norm_num)
  · refine le_max_of_le_right ?_
    rw [hz,MoveSearch.spread,ite_eq_right (by omega),ite_eq_left ⟨rfl,Or.inl (by omega)⟩]
    exact le_max_of_le_right (add_le_add hv.far le_rfl)

end TetrominoDeposition.Sh.Upright.Ties
