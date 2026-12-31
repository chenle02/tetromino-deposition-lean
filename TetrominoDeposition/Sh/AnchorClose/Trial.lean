/- Le Chen. V.3. Transfer the midpoint test to each deterministic panel. Book, Chapters 16
and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Points
public import TetrominoDeposition.Sh.AnchorClose.Copies

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Graphical PanelBands AnchorCylinder.Bands

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {a t r d h δ : ℝ} {z : ℤ}

omit [MeasurableSpace Ω] in
lemma sampled_mid {w : Ω × Ω} {i : ℤ} (ha : a+t ≤ 0)
    (hi : i ∈ Points a t z r d (sample N w)) :
    ∃ p, EligibleMid a t z r d (N w.2) p ∧ p.site (before (a+t/2)) = i := by
  obtain ⟨p,hp,ho,hs,hf,he⟩ := hi
  exact ⟨p,⟨⟨(sample_across ha).mp hp,fun q hq =>
    ho q ((sample_across ha).mpr hq)⟩,hs,hf⟩,he⟩

/-- Local tests live on axes. Only the two second halves enter the bound on
the original space. The raw event need not be measurable. -/
lemma trial (hN : Clocks P N) (hs : S.Physical g) (hδ : 0 < δ)
    (hb : a+t ≤ 0 →
      (P.prod P).real {ω | ∃ p q, EligibleMid a t z r d (N ω.1) p ∧
        EligibleMid a t z r d (N ω.2) q ∧
        |(p.site (before (a+t/2)):ℝ) - q.site (before (a+t/2))| ≤ h} ≤ δ) :
    let D := world hN hs
    let Y := Points a t z r d
    ∃ E, MeasurableSet E ∧ PairLocal a (a+t) E ∧ (D.μ.prod D.μ).real E ≤ δ ∧
      (a+t ≤ 0 → ReadsPair (fun X => Near h (Y X.1) (Y X.2)) E) := by
  intro D Y
  by_cases ha : a+t ≤ 0
  · obtain ⟨E,he,hl⟩ := local_reads a t z r d h
    refine ⟨E,he.1,hl,le_trans ?_ (hb ha),fun _ => he⟩
    have hp : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P := measurePreserving_snd
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← (pair_map D).measure_preimage he.1.nullMeasurableSet]
    conv_rhs => rw [← (hp.prod hp).map_eq]
    refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (hp.prod hp).measurable.aemeasurable _)
    filter_upwards [pair_support D] with w hw hmem
    obtain ⟨i,hi,j,hj,hd⟩ := (he.2 (readout D w) hw.1 hw.2).mp hmem
    obtain ⟨p,hp,h₁⟩ := sampled_mid (w := w.1) (N := N) ha hi
    obtain ⟨q,hq,h₂⟩ := sampled_mid (w := w.2) (N := N) ha hj
    exact ⟨p,q,hp,hq,by rw [h₁,h₂]; exact hd⟩
  · refine ⟨∅,MeasurableSet.empty,?_,by simpa using hδ.le,fun h => (ha h).elim⟩
    intro X _
    exact ⟨⟨MeasurableSet.empty,fun _ _ _ _ _ => rfl⟩,
      ⟨MeasurableSet.empty,fun _ _ _ _ _ => rfl⟩⟩

end TetrominoDeposition.Sh.SquareClose
