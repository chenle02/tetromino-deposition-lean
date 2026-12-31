/-
Le Chen. T:sh-order, I12e. P:sh-bar-exchange B5. Book, Chapter 20. Proof of the
comparison.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofCapped
public import TetrominoDeposition.Sh.UprightWindowsProofMeeting

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh

open Upright.Windows

/-- The same middle pieces transport competitive paths under all six
options. This determines the two normalized price readers and both
rightmost-winner insertion tests. -/
theorem uprightWindows.{u} : UprightWindows.{u} := by
  intro paths units s s' hs hs' L V hL fs fs' cs cs' clocks arrays
  choose A ha using arrays.1
  obtain ⟨H,hh⟩ := arrays.2
  have h : Match s s' V L A H :=
    ⟨hs,hs',hL,fs,fs',cs,cs',clocks,ha,hh⟩
  have eq := h.XL paths
  exact ⟨eq,(capped_eq units hs' hL).trans (eq.trans (capped_eq units hs hL).symm),
    h.meeting paths⟩

end TetrominoDeposition.Sh
