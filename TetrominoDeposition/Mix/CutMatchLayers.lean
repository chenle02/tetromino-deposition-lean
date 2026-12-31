/-
Le Chen. A part of the proof: `Exchange/MatchLayers` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchAll
public import TetrominoDeposition.Exchange.MatchLayers
public import TetrominoDeposition.Mix.CutMatchStrip
public import TetrominoDeposition.Exchange.MatchStrip
public import TetrominoDeposition.Exchange.MatchMiddle

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Lines

variable {X Y : AxisZ} {o : ZeroOption} {p : History} {Q : Set (ℝ × Tag)} {t₀ t₁ : Fin 4 → ℝ}

/-- Near a face a path that follows a line is near the end of this line. The face is the
early one for x = 0 and the late one for x = d. -/
lemma near_face {S : Spans} {a r d e D x : ℝ} {l : Datum} {q : History} (hn : Near S a r d e l q)
    (hd : 0 < d) (hs : |l.2.1-l.1| ≤ D*d) {b : Layer} (hb : q.On none b)
    (hx : |(time b-a)/r - x| ≤ e) : |(q.site b:ℝ)/S.W r - l.at d x| ≤ (1+D)*e := by
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) hd
  have h1 : |l.at d ((time b-a)/r) - l.at d x| ≤ D*e := by
    have h2 : l.at d ((time b-a)/r) - l.at d x = (l.2.1-l.1)/d*((time b-a)/r-x) := by
      unfold Datum.at
      ring
    rw [h2,abs_mul,abs_div,abs_of_pos hd]
    exact mul_le_mul ((div_le_iff₀ hd).mpr hs) hx (abs_nonneg _) hD
  have h3 := abs_sub_le ((q.site b:ℝ)/S.W r) (l.at d ((time b-a)/r)) (l.at d x)
  linarith [hn b hb]

end TetrominoDeposition.Mix.CutMatching
