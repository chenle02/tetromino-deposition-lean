/-
Le Chen. One restriction for all the children of a division. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripVisitsIndex
public import TetrominoDeposition.Cell.StripVisitsChild
public import TetrominoDeposition.Cell.StripRestrictClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripVisits

theorem stripVisits : StripVisits := by
  intro T s l j n ν ht hs t a
  choose v hv use using fun (i : Fin j) (k : Fin n) =>
    child T (a i k) l ν (end_le ht hs i k)
  refine ⟨v,hv,?_⟩
  intro α ρ _ hc u b m z q B R π C S W L K hW hB hb hR hπ hC hj Y G A I hA
    herr hchange F hF hf w Z hw hZ J D E U V
  have hJ : (J.card:ℝ) ≤ 3*R^12 := (triples j n K).trans_le hj
  have ha : NullMeasurableSet A ρ := level hc T u b m ((1-3/q)*z)
  let Δ := fun p : Fin j × Fin n × ℤ =>
    delta T (a p.1 p.2.1) l (v p.1 p.2.1) u b m z q W p.2.2
  have hr := stripRestrict Film (Film × Film × Film) ρ (ρ.prod (ρ.prod ρ)) _ J
    B S R π C hB hb hR hπ hC hJ A F ha hF.nullMeasurableSet hA hf G
    (fun p => w p.1) D E Δ
  have hh := hr (by
    rintro ⟨i,k,r⟩ _
    obtain ⟨hm,h01,he,hi⟩ := hw i
    obtain ⟨hz,hb'⟩ := hZ i k
    obtain ⟨hm',hrest⟩ := use i k α ρ hc u b m z q B R π C S W L hW hB
      (hchange i k) (w i) (Z i k) hm h01 (hi k) hz hb' r
    exact ⟨hm'.nullMeasurableSet, hm.aemeasurable, .of_forall h01,
      (flag he Y b m ((1-3/q)*z)).trans_le (herr i), hrest⟩)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.2⟩

end TetrominoDeposition.Cell
