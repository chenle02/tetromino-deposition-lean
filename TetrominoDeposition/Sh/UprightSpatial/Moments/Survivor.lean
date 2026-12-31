/-
Le Chen. I8b. Book, Chapter 20. A launch followed by a shift preserves the selected offer
at i or i−1.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Units
public import TetrominoDeposition.Bar.TieLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion

open Graphical Upright Bar
open BarTest (free)

variable {x : Counts} {s t : Time} {n : ℕ} {a i : ℤ}

open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup)

lemma survives {A J : ℤ → WithBot ℝ} {b : ℝ} (z i : ℤ) :
    let A' := launchArr stay move z A
    let J' := launchArr stay move z J
    let f := shiftArr (tieArr A' J' b) (tieLab A' J' b)
    ∃ j, (j = i-1 ∨ j = i) ∧ tieArr A J b i ≤ f j := by
  intro A' J' f
  have h : tieArr A J b i ≤ tieArr A' J' b i :=
    max_le_max (le_launchArr (by norm_num [stay]))
      (add_le_add_left (le_launchArr (by norm_num [stay])) _)
  by_cases hl : tieLab A' J' b i = some true
  · refine ⟨i-1,.inl rfl,h.trans ?_⟩
    simpa only [sub_add_cancel] using (le_shift_left (F := tieArr A' J' b)
      (lab := tieLab A' J' b) (x := i-1) (by simpa using hl))
  · exact ⟨i,.inr rfl,h.trans (by unfold f shiftArr; rw [ite_eq_right hl]; exact le_max_left _ _)⟩

def base (x : Counts) (s t : Time) (n : ℕ) (a z : ℤ) : ℝ :=
  WithBot.unbotD 0 (tieFirst z (dA x edgeMarks s t (offers n))
    (dJ x edgeMarks s t (offers n)) (hMax x edgeMarks s) a)

lemma base_lower (hx : good x) (hst : s ≤ t) (z : ℤ)
    (hi : total x t s n a i = ↑(optimum x t n a)) :
    4 * optimum x t n a - 4 * |free x s i - free x s (i-1)| ≤ base x s t n a z := by
  let A := dA x edgeMarks s t (offers n)
  let J := dJ x edgeMarks s t (offers n)
  let F := tieArr (launchArr stay move z A) (launchArr stay move z J) a
  let L := tieLab (launchArr stay move z A) (launchArr stay move z J) a
  let H := hMax x edgeMarks s
  let G := gSup (shiftArr F L) H
  have hb : BddAbove (range fun y => shiftArr F L y + H y) :=
    bdd_total (finite_shift (finite_tieArr (finite_launch stay move z (finite_dA hx))
      (finite_launch stay move z (finite_dJ hx)) a))
  obtain ⟨j,hj,h⟩ := survives (A := A) (J := J) (b := a) z i
  let D := 4 * |free x s i - free x s (i-1)|
  have hD : H i ≤ H j + (D : WithBot ℝ) := by
    unfold H D
    rw [continuation hx,continuation hx,← WithBot.coe_add,WithBot.coe_le_coe]
    rcases hj with rfl | rfl
    · linarith [le_abs_self (free x s i - free x s (i-1))]
    · linarith [abs_nonneg (free x s j - free x s (j-1))]
  have hw : (↑(4 * optimum x t n a : ℝ) : WithBot ℝ) ≤ G + (D : WithBot ℝ) := by
    rw [← cells_coe,← hi,← total_cells hx hst]
    refine (add_le_add h hD).trans ?_
    rw [← add_assoc]
    exact add_le_add_left (le_csSup hb ⟨j,rfl⟩) _
  have hg : G ≠ ⊥ := by
    intro he
    rw [he,WithBot.bot_add] at hw
    exact (not_le.mpr (WithBot.bot_lt_coe _)) hw
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp hg
  change _ ≤ WithBot.unbotD 0 G
  rw [← hu,WithBot.unbotD_coe]
  rw [← hu,← WithBot.coe_add,WithBot.coe_le_coe] at hw
  exact sub_le_iff_le_add.mpr hw

end TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion
