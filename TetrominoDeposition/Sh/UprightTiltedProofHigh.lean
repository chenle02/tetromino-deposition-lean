/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. The penalty threshold
is measurable and uses just its panel. Adapted from Shells.Diameter.ExcessDef, BinsTail and
Shells.Tilted.UniformBins.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofRead
public import TetrominoDeposition.Shells.Tilted.UniformBins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter

/-- Some history on the Diameter.panel starts in the bin [z, z + w) and has
|d|/(2w) - cost/b above u. -/
def High (b v w a t z u : ℝ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a t X p ∧ (p.start:ℝ) ∈ Ico z (z + w) ∧
    u < |(p.displacement:ℝ)| / (2*w) - Upright.cost v p / b

theorem high_reader (b v w a t z u : ℝ) : ∃ A, Reads (High b v w a t z u) A := by
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ p : History,
      p.Across (id X) none (before a) (before (a+t)) ∧ ((p.start:ℝ) ∈ Ico z (z + w) ∧
        u < |(p.finish:ℝ) - p.start| / (2*w) - (v*t - Upright.pay p) / b)) := by
    refine visible_path fun p hp => Visible.of_meas ?_
    have hs : Measurable (fun X => ((p X).start:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp hp.start
    have hf : Measurable (fun X => ((p X).finish:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp hp.finish
    have hd : Measurable (fun X => |((p X).finish:ℝ) - (p X).start|) :=
      continuous_abs.measurable.comp (hf.sub hs)
    exact (hs measurableSet_Ico).inter (measurableSet_lt measurable_const
      ((hd.div_const _).sub ((measurable_const.sub hp.reward).div_const _)))
  obtain ⟨A, hA, h⟩ := H
  refine ⟨A, hA, fun X hX => (h X hX).trans ?_⟩
  refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
  have hd : p.duration = t := panel_duration hp
  simp only [History.displacement, Upright.cost, hd, Int.cast_sub]

lemma high_move {X Y : AxisZ} {a a₂ t : ℝ}
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (a₂+s) z) {b v w z u : ℝ}
    (hX : High b v w a t z u X) : High b v w a₂ t z u Y := by
  obtain ⟨p,hp,hz,hu⟩ := hX
  refine ⟨_,move_panel h hp,hz,?_⟩
  rwa [Slab.carry_displacement, Slab.carry_cost]

lemma high_iff {X Y : AxisZ} {a a₂ t : ℝ}
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (a₂+s) z) {b v w z u : ℝ} :
    High b v w a t z u X ↔ High b v w a₂ t z u Y :=
  ⟨high_move h, high_move fun s hs z => (h s hs z).symm⟩

def BinsWith {Ω : Type*} [MeasurableSpace Ω] (τ C t₁ : ℝ) (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
    ∃ Z : AxisZ → ℝ, Measurable Z ∧ (Region.mk a (a+t) univ).Local Z ∧
      Integrable (fun X => Real.exp (τ*Z X)) (P.map f) ∧
      (∫ X, Real.exp (τ*Z X) ∂P.map f) ≤ C ∧
      ∀ᵐ ω ∂P, 0 ≤ Z (f ω) ∧
        ∀ p : History, Diameter.panel a t (f ω) p → (p.start:ℝ) ∈ Ico z (z + S.W t) →
          |(p.displacement:ℝ)| / (2*S.W t) - Z (f ω) ≤ Upright.cost v p / S.B t

lemma binsWith_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} {S : Scales} {v : ℝ}
    (hf : Measurable f) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    {C s t₁ : ℝ} (hC : 0 < C) (hs : 0 < s)
    (ht : ∀ t, t₁ ≤ t → ∀ a z : ℝ, ∀ n : ℕ,
      P.real {ω | High (S.B t) v (S.W t) a t z (n+1) (f ω)} ≤ C * Real.exp (-(2*s*(n+1)))) :
    BinsWith s (levelBound C s) t₁ P f S v := by
  intro t h a z
  choose A hA using fun n : ℕ => high_reader (S.B t) v (S.W t) a t z (n+1)
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have htail : ∀ n : ℕ, (P.map f).real (A n) ≤ C * Real.exp (-(2*s*(n+1))) := fun n => by
    refine le_trans (le_of_eq ?_) (ht t h a z n)
    rw [map_measureReal_apply hf (hA n).1]
    refine measureReal_congr ?_
    filter_upwards [hr] with ω hω using (hA n).2 _ hω
  obtain ⟨hi, hb, hae⟩ := levels (fun n => (hA n).1) hC hs htail
  refine ⟨levelVar s A, levelVar_meas s fun n => (hA n).1, ?_, hi, hb, ?_⟩
  · intro X Y hX hY hXY
    refine levelVar_congr s fun n => ((hA n).2 X hX).trans (Iff.trans ?_ ((hA n).2 Y hY).symm)
    exact high_iff fun r hr z =>
      hXY (a+r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ z (mem_univ _)
  · filter_upwards [ae_of_ae_map hf.aemeasurable hae, hr] with ω hω hreg
    refine ⟨zero_le_one.trans (one_le_levelVar hs A _), fun p hp hz => ?_⟩
    have := hω (|(p.displacement:ℝ)| / (2*S.W t) - Upright.cost v p / S.B t)
      fun n hn => ((hA n).2 _ hreg).mpr ⟨p, hp, hz, hn⟩
    linarith

end TetrominoDeposition.Sh.Upright.TiltedPanel
