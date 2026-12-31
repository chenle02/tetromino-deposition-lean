/-
Le Chen. P:sh-chord A4b. Restriction on the common third-level event. Book, Chapters 14 and
20. Adapted from Cell/StripVisitsClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitChild
public import TetrominoDeposition.Sh.Chord.MedianIteration.Replacement
public import TetrominoDeposition.Cell.StripVisitsIndex
public import TetrominoDeposition.Cell.StripRestrictClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (inStrip fromMedian)

open Marked

theorem markStripVisits : MarkStripVisits := by
  intro T s l j n ν ht hs t a
  choose v hv use using fun (i : Fin j) (k : Fin n) =>
    forChild T (a i k) l ν (StripVisits.end_le ht hs i k)
  refine ⟨v,hv,?_⟩
  intro η _ ρ _ hc u b m z q B R π C S W L K hW hB hb hR hπ hC hj Y G A I hA
    herr hchange
  obtain ⟨pick,hp⟩ := exists_selected hc T u
  refine ⟨pick,hp,?_⟩
  intro F hF hf w Z hw hZ J D E U V
  have hJ : (J.card:ℝ) ≤ 3*R^12 := (StripVisits.triples j n K).trans_le hj
  have ha : NullMeasurableSet A ρ := level hc T u b m ((1-3/q)*z)
  let Δ := fun p : Fin j × Fin n × ℤ =>
    change (refreshChild (a p.1 p.2.1) l (v p.1 p.2.1)) (inStrip W p.2.2)ᶜ
      (rampReader T u b m z q)
  have hr := stripRestrict Film (Film × Film × Film) ρ (ρ.prod (ρ.prod ρ)) _ J
    B S R π C hB hb hR hπ hC hJ A F ha hF.nullMeasurableSet hA hf G
    (fun p => w p.1) D E Δ
  have hh := hr (by
    rintro ⟨i,k,r⟩ _
    obtain ⟨hm,h01,he,hi⟩ := hw i
    obtain ⟨hz,hb'⟩ := hZ i k
    obtain ⟨hm',hrest⟩ := use i k η ρ hc u b m z q B R π C S W L hW hB
      (hchange i k) pick hp (w i) (Z i k) hm h01 (hi k) hz hb' r
    exact ⟨hm', hm.aemeasurable, .of_forall h01,
      (flag he Y b m ((1-3/q)*z)).trans_le (herr i), hrest⟩)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.2⟩

/-- The three marked strip estimates for arbitrary laws of the full mark. -/
theorem markVisits : MarkVisits :=
  ⟨markStripReplacement, markStripIntegral, markStripVisits⟩

end TetrominoDeposition.Sh.Link
