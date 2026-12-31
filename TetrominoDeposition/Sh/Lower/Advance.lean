/-
Le Chen. An optimal left path carries a gain through every later decision. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Boundary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell.Competition

variable {j i : ℤ} {e : Bool} {h : Profile ℝ} {p : Race} {x : ℝ}

lemma floor_step (Z : Board) (i : ℤ) (e : Bool) (j : ℤ) :
    Z j ≤ MoveSearch.spread 1 Z i e j := by
  unfold MoveSearch.spread
  split
  · subst j
    exact le_add_of_nonneg_right zero_le_one
  · split
    · exact le_max_left _ _
    · exact le_rfl

lemma floor_act (Y : Pair) (i : ℤ) (e : Bool) (j : ℤ) :
    Cell.Competition.score Y j ≤ Cell.Competition.score (MoveSearch.act 1 Y i e) j :=
  max_le_max (floor_step _ _ _ _) (floor_step _ _ _ _)

lemma advance_at (h : Profile ℝ) (i : ℤ) (e : Bool) :
    ∃ j, ∀ Z : Board, Z i + (MoveSearch.readRow 1 (i,e) h i : Value) ≤
      MoveSearch.spread 1 Z i e j + (h j : Value) := by
  obtain ⟨j,hm,he⟩ : ∃ j : ℤ, (j = i ∨ e = true ∧ (j = i-1 ∨ j = i+1)) ∧
      MoveSearch.readRow 1 (i,e) h i = h j + 1 := by
    simp only [MoveSearch.readRow,ite_true]
    cases e with
    | false => exact ⟨i,Or.inl rfl,rfl⟩
    | true =>
      rcases max_choice (h i + 1) (max (h (i-1)+1) (h (i+1)+1)) with g|g
      · exact ⟨i,Or.inl rfl,g⟩
      rcases max_choice (h (i-1)+1) (h (i+1)+1) with u|u
      · exact ⟨i-1,Or.inr ⟨rfl,Or.inl rfl⟩,g.trans u⟩
      · exact ⟨i+1,Or.inr ⟨rfl,Or.inr rfl⟩,g.trans u⟩
  refine ⟨j, fun Z => ?_⟩
  rw [he,add_comm (h j),WithBot.coe_add,WithBot.coe_one,← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold MoveSearch.spread
  split
  · exact le_rfl
  · rename_i hj
    rw [ite_eq_left (hm.resolve_left hj),WithBot.coe_one]
    exact le_max_right _ _

def Ahead (p : Race) (h : Profile ℝ) (x : ℝ) : Prop :=
  ∃ j, (x:Value) ≤ p.original.left j + (h j:Value) ∧
    ((x+1:ℝ):Value) ≤ Cell.Competition.score p.enlarged j + (h j:Value)

lemma Ahead.next (hwin : Wins p.original (MoveSearch.readRow 1 (i,e) h) x)
    (ho : Ordered p.original p.cut) (g : Ahead p (MoveSearch.readRow 1 (i,e) h) x) :
    Ahead (MoveSearch.send 1 p (some i,e)) h x := by
  obtain ⟨j,hj,hg⟩ := g
  by_cases he : j = i
  · subst j
    have hi := left_unique ho (le_antisymm (evaluates_le hwin.1 i) hj) hwin.2
    obtain ⟨z,hz⟩ := advance_at h i e
    refine ⟨z,hj.trans (hz _),hg.trans ?_⟩
    have eq : assign p.cut (some i) = i := ite_eq_left hi
    change _ ≤ Cell.Competition.score (MoveSearch.act 1 p.enlarged (assign p.cut (some i)) e) z + _
    rw [eq]
    unfold Cell.Competition.score
    rcases max_choice (p.enlarged.left i) (p.enlarged.right i) with hu|hu <;> rw [hu]
    · exact (hz _).trans (add_le_add (le_max_left _ _) le_rfl)
    · exact (hz _).trans (add_le_add (le_max_right _ _) le_rfl)
  · have heq : MoveSearch.readRow 1 (i,e) h j = h j := ite_eq_right he
    rw [heq] at hj hg
    exact ⟨j,hj.trans (add_le_add (floor_step _ _ _ _) le_rfl),
      hg.trans (add_le_add (floor_act _ _ _ _) le_rfl)⟩

end TetrominoDeposition.Sh.Lower
