/- Le Chen. V.3. An exception on the original realization, valid at all good samples. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.World
public import TetrominoDeposition.Sh.AnchorClose.Shift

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

open Graphical PanelBands
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {a t y w d h δ : ℝ}

/-- Pull back the same measurable test on the negative half. Its value on
a good single clock agrees with the full disjoint-pair event. -/
lemma pullback (hN : Clocks P N) (hs : S.Physical g) (ha : a+t ≤ 0)
    {A : Set AxisZ} (hr : Reads (DisjointPair (g 0) a t y w d h) A)
    (hp : (world hN hs).μ.real A ≤ δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ ENNReal.ofReal δ ∧
      ∀ ω ∉ E, good (N ω) → ¬ DisjointPair (g 0) a t y w d h (Anchor.axis (N ω)) := by
  let E := (Anchor.axis ∘ N) ⁻¹' A
  have he : MeasurableSet E := hr.1.preimage (Anchor.axis_meas.comp hN.1)
  refine ⟨E,he,?_,fun ω hω hg hw => hω ((hr.2 _ (Anchor.axis_regular hg.1)).mpr hw)⟩
  have hp' : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P := measurePreserving_snd
  rw [← ofReal_measureReal (μ := P) (s := E)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hp)
  rw [measureReal_def,← hp'.measure_preimage he.nullMeasurableSet,
    (world hN hs).transport hr.1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(gridData hN).reg,
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae hN)] with ω hX hn hE
  obtain ⟨p,q,hp,h₁,h₂,hq,h₃,h₄,h₅,h₆⟩ :=
    (hr.2 _ (Anchor.axis_regular hn)).mp hE
  exact (hr.2 _ hX).mpr ⟨p,q,(sample_across ha).mpr hp,h₁,h₂,
    (sample_across ha).mpr hq,h₃,h₄,h₅,h₆⟩

end TetrominoDeposition.Sh.SquareClose
