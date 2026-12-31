/-
Le Chen. Expected priced maximum under splitting. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitMean.Integrability
public import TetrominoDeposition.Ring.SplitMean.Tails

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

/-- For each deterministic exterior, the unrestricted win probability is the strict tail of the
maximum. Apply at each level. -/
theorem splitMean.{u} : SplitMean.{u} := by
  intro L _ μ _ T A D hd hp f g θ η hθη S _ P _ N B U h S' _ Q _ N' B' U' h' Y X X'
  have hL : 3 ≤ L := hp.elim (fun h => le_trans (by decide) h.1) (fun h => h.1)
  obtain ⟨lx, mx, hx⟩ := SplitMean.integrable_top hL hd h f g
  obtain ⟨ly, my, hy⟩ := SplitMean.integrable_top hL hd h' f g
  refine ⟨mx, hx, my, hy, SplitMean.compare_tails hx hy lx ly ?_⟩
  intro s
  have hw := (ringSplitting.{u}.2.2 L μ T A D hd none hp f g s θ η hθη
    S P N B U h S' Q N' B' U' h').2.2
  simpa only [X, X', Y, SplitMean.win_peak (SplitMean.fits hL _),
    SplitMean.top_peak (SplitMean.fits hL _)] using hw

end TetrominoDeposition.Ring
