/- Le Chen. X3. Combine the price and meeting alternatives on ordinary clocks. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Meeting
public import TetrominoDeposition.Sh.VacancyBounds.Witness

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

lemma enlarge {r s : ℝ} (h : Deficits D z a d r) (hle : r ≤ s) :
    Deficits D z a d s := by
  obtain ⟨u,w,hu,hw,h₁,h₂⟩ := h
  exact ⟨u,w,hu,hw,Icc_subset_Icc_right hle h₁,Icc_subset_Icc_right hle h₂⟩

end TetrominoDeposition.Sh.Vacancy.Bounds

namespace TetrominoDeposition.Sh

open Graphical Anchor Vacancy Vacancy.Bounds

/-- X3 depends on the deterministic X1a only. The definitions of X
and Y come from X1b. Neither integrated law is required here. -/
theorem anchorVacancyBounds (h : AnchorVacancy) : AnchorVacancyBounds := by
  intro n hn T hT A B hs o ho D z P R a d
  obtain ⟨hc,hi⟩ := face_valid ho
  obtain ⟨_,_,reg,hb⟩ := (h.2 n hn T hT A B hs).1 _ hc hi
  have ha : Opt D.A D.H a := full_opt hn A hc hi
  have hd : Opt D.B D.H d := full_opt hn B hc hi
  have hr : Ranges D z := ranges reg ha z
  have hp := price_bounds reg hr ha hd
  refine ⟨hr,hp,integral_bound hr hb hp,fun hy => (meeting h.1 hn hy hr).1,?_⟩
  intro hpos
  suffices e : Deficits D z a d (1 + 2*P + R) ∧ Interval D z from
    ⟨e.1,witnesses hn hc hi rfl hr e.2 e.1⟩
  rcases lt_or_ge 0 (Y n T A B o) with hy|hy
  · obtain ⟨hs',hI⟩ := meeting h.1 hn hy hr
    have hR : 2 ≤ R := (variation hr).2
    exact ⟨enlarge hs' (by change 1 + 2*P ≤ 1 + 2*P + R; linarith),hI⟩
  have hx : 0 < X n T A B o := by linarith
  obtain ⟨b,hg⟩ := has_gain (show 0 < price D z from hx)
  obtain ⟨he,_,_,hd',_⟩ := hp.2 b hg
  exact ⟨hd',interval_of_split he.1.le he.2 (ne_bot_of_gt he.1)⟩

end TetrominoDeposition.Sh
