/-
Le Chen. T:sh-order, I10f. Pulling the slab error through the independent-copy
experiment. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatProofSampling

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales Shape)

open Graphical (Counts Clocks Time good)

universe u

lemma slab_error {S : Scales} {w : ℝ → ℝ} {F : Shape} {B₀ ε C q l : ℝ}
    {k : ℕ} {e : Time} {s z u δ : ℝ} (geom : Geometry) (h : Dual.Standing S w)
    (hc : cone w q l) (hf : F.Valid S w B₀) (hq : F.q ≤ q) (hl : F.slope ≤ l)
    (hε : ε ≤ 1) (cmp : SlabBound.{u} e s δ (CostComparison S w q l ε C k e s z u))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (hg : ∀ᵐ ω ∂P, good (N ω)) :
    (P.prod P).real {ω | ¬ Ordinary.Estimate S (w 0) F ε C k (-((e:ℝ)+s)) s z u
      (copies N ω)} ≤ δ := by
  obtain ⟨E,_,_,herr,hE⟩ := cmp
  have hδ := herr Ω P N hn
  rw [← lift_snd] at hδ
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hδ
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hg] with ω hω
  intro hbad hmem
  have hc' := Ordinary.estimate geom h hc hf hq hl hε hω (hE _ hω hmem)
  have he : (Anchor.axis (N ω.2)).2 = (copies N ω).2 := rfl
  exact hbad (transfer he (by linarith [NNReal.coe_nonneg e]) hc')

end TetrominoDeposition.Sh.Upright.Repetition
