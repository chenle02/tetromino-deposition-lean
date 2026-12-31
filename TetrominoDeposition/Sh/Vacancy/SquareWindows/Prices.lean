/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}

def launchSite (b : Bool) : ℤ := if b then 0 else 1

def part (s : Trial) (L β : ℝ) (b : Bool) : ℝ :=
  if edge s β then
    let y := missingOffset b (west s) (east s β)
    min L (max (reward b (west s) (east s β) - floorBid s β L y -
      gap s β L (launchSite b)) 0)
  else 0

lemma part_nn (s : Trial) (hL : 1 ≤ L) (β : ℝ) (b : Bool) : 0 ≤ part s L β b := by
  unfold part
  split
  · exact le_min (by linarith) (le_max_right _ _)
  exact le_rfl

lemma Link.part_le (d : Link s t V L a h) (hL : 1 ≤ L) (β : ℝ) (b : Bool) :
    part s L β b ≤ part t L β b := by
  have hn := part_nn t hL β b
  by_cases ep : 0 < part s L β b
  · have he : edge s β := by
      by_contra h'
      simp only [part,ite_eq_right h',lt_self_iff_false] at ep
    rw [part,ite_eq_left he] at ep ⊢
    dsimp only at ep ⊢
    have hh := (lt_max_iff.mp ((lt_min_iff.mp ep).2)).resolve_right (lt_irrefl _)
    have lo := (gap_nn s β L (launchSite b)).trans (le_of_lt (sub_pos.mp hh))
    obtain ⟨ht,ey,e⟩ := d.missingOffset_scores hL he b rfl (sub_nonneg.mp lo)
    have hj : launchSite b = 0 ∨ launchSite b = 1 := by cases b <;> simp [launchSite]
    rw [part,ite_eq_left ht]
    dsimp only
    rw [ey,e,d.gap_eq hL hj β]
  exact (le_of_not_gt ep).trans hn

lemma reassemble (s : Trial) (L β : ℝ) :
    s.relative L β = if |β| ≤ L then part s L β true + part s L β false else 0 := by
  change cappedGain (dataAt s) (s.best true) (s.best false) L s.o.2 (priceAt s β) = _
  have e : priceAt s β - (s.best true - s.best false) = β := add_sub_cancel_right _ _
  rw [cappedGain,e]
  by_cases hβ : |β| ≤ L
  · simp only [hβ,ite_true,true_and]
    by_cases he : edge s β
    · unfold edge at he
      simp only [he,part,edge,ite_true,cappedTerm,missingLeft,missingRight,
        reward,missingOffset,plusA,plusB,launchSite,ite_false,Bool.false_eq_true,
        add_zero,west,east,gap,floorBid,floorAt]
      have sub (u f v k : ℝ) : u - (f - v) - (k - f) = u+v-k := by ring
      simp only [sub]
      split_ifs <;> simp_all only [gt_iff_lt,ite_true,ite_false,add_zero,sub_eq_add_neg]
    unfold edge at he
    simp only [part,edge,he,ite_false,add_zero]
  simp [hβ]

lemma Link.relative_eq (d : Link s t V L a h) (hL : 1 ≤ L) (β : ℝ) :
    s.relative L β = t.relative L β := by
  have e (b : Bool) := le_antisymm (d.part_le hL β b) (d.symm.part_le hL β b)
  rw [reassemble,reassemble,e,e]

lemma integral_relative (s : Trial) (L : ℝ) :
    (∫ β, s.relative L β) = capped s.n s.T s.A s.B s.o L := by
  unfold Trial.relative capped
  exact integral_add_right_eq_self _ _

lemma Link.capped_eq (d : Link s t V L a h) (hL : 1 ≤ L) :
    capped s.n s.T s.A s.B s.o L = capped t.n t.T t.A t.B t.o L := by
  rw [← integral_relative s,← integral_relative t,funext (d.relative_eq hL)]

end TetrominoDeposition.Sh.Vacancy.SquareWindows
