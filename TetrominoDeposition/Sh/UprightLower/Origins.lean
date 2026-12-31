/- Le Chen. I6. Adapted from Sh/Lower/Origins. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Contest

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

variable {i j k : ℤ} {e : Bool} {h : Profile ℝ} {Z : Board} {Y : Pair} {x : ℝ}

lemma old_score {v : Value} {y : ℝ} (e : v + (y:Value) = x) :
    v = ((x-y:ℝ):Value) := by
  rcases v with _|r
  · change (⊥ : Value) + (y:Value) = x at e; simp at e
  · change (r:Value) + (y:Value) = x at e
    rw [← WithBot.coe_add, WithBot.coe_eq_coe] at e
    exact congrArg (fun a : ℝ => (a:Value)) (eq_sub_of_add_eq e)

lemma from_ring (hi : e = true ∧ (j = i-1 ∨ j = i+1))
    (hv : Z i + ((3/4:ℝ):Value) + (h j : Value) = x)
    (ha : evaluates Z (MoveSearch.readRow (3/4) (i,e) h) x) :
    Z i + (MoveSearch.readRow (3/4) (i,e) h i : Value) = x := by
  obtain ⟨rfl,hij⟩ := hi
  have hj : h j + 3/4 ≤ MoveSearch.readRow (3/4) (i,true) h i := by
    simp only [MoveSearch.readRow, ite_true]
    rcases hij with rfl|rfl
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  refine le_antisymm (evaluates_le ha i) (hv.symm.le.trans ?_)
  rw [add_assoc,add_comm ((3/4:ℝ):Value)]
  exact add_le_add le_rfl ((WithBot.coe_add (h j) (3/4)).symm.le.trans (WithBot.coe_le_coe.mpr hj))

lemma origin (ha : evaluates Z (MoveSearch.readRow (3/4) (i,e) h) x)
    (hb : MoveSearch.spread (3/4) Z i e j + (h j:Value) = x) :
    (Z j + (MoveSearch.readRow (3/4) (i,e) h j : Value) = x) ∨
    (e = true ∧ (j = i-1 ∨ j = i+1) ∧
      Z i + (MoveSearch.readRow (3/4) (i,e) h i : Value) = x ∧
      Z i + ((3/4:ℝ):Value) + (h j : Value) = x) := by
  by_cases hji : j = i
  · subst j
    have he : h i + 1 ≤ MoveSearch.readRow (3/4) (i,e) h i := by
      cases e <;> simp [MoveSearch.readRow]
    left
    simp only [MoveSearch.spread,ite_true] at hb
    refine le_antisymm (evaluates_le ha i) (hb.symm.le.trans ?_)
    rw [add_assoc,add_comm (1:Value)]
    exact add_le_add le_rfl ((WithBot.coe_add (h i) 1).symm.le.trans (WithBot.coe_le_coe.mpr he))
  have hr : MoveSearch.readRow (3/4) (i,e) h j = h j := ite_eq_right hji
  simp only [MoveSearch.spread,hji,ite_false] at hb
  rw [hr]
  split at hb
  · rename_i hcond
    rcases max_choice (Z j) (Z i + ((3/4:ℝ):Value)) with hmax|hmax <;> rw [hmax] at hb
    · exact Or.inl hb
    · exact Or.inr ⟨hcond.1,hcond.2,from_ring hcond hb ha,hb⟩
  · exact Or.inl hb

lemma left_unique (ho : Ordered Y k) (hl : Y.left j + (h j:Value) = x)
    (hr : evaluates Y.right h x) : j ≤ k := by
  by_contra! hkj
  rcases ho.2 j hkj with hz|hlt
  · simp [hz] at hl
  have hle := evaluates_le hr j
  have := old_score hl
  rw [this] at hlt
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt (bot_lt_of_lt hlt))
  rw [← hw,WithBot.coe_lt_coe] at hlt
  rw [← hw,← WithBot.coe_add,WithBot.coe_le_coe] at hle
  linarith

lemma right_unique (ho : Ordered Y k) (hr : Y.right j + (h j:Value) = x)
    (hl : evaluates Y.left h x) (hno : ¬ shared Y h x x) : k < j := by
  by_contra! hj
  exact hno ⟨j,le_antisymm (evaluates_le hl j)
    (hr.symm.le.trans (add_le_add (ho.1 j hj) le_rfl)),hr⟩

end TetrominoDeposition.Sh.Upright.Ties
