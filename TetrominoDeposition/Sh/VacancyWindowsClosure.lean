/- Le Chen. X4a and B5, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyCapReaders
public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Prices
public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Meetings
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh
open Vacancy Vacancy.SquareWindows

theorem anchorVacancyWindows : AnchorVacancyWindows := by
  constructor
  · intro s hs L hL
    have ht : 0 < s.T := by exact_mod_cast hs.2.2.1.trans hs.2.2.2
    obtain ⟨hi,hx,hb⟩ := (capReaders s.T ht s.A s.B hs.2.1 L).2 (by linarith) s.n hs.1 s.o hs.2.2
    exact ⟨hi,hx,hb.trans (min_le_left _ _)⟩
  intro s t hs ht L hL V fs ft cs ct hag
  obtain ⟨he,ha,h,hh⟩ := hag
  choose a ea using ha
  have d : Link s t V L a h := ⟨hs,ht,fs,ft,cs,ct,he,ea,hh⟩
  exact ⟨Filter.Eventually.of_forall (d.relative_eq hL),d.capped_eq hL,d.meeting_eq hL⟩

end TetrominoDeposition.Sh
