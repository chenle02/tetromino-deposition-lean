/-
Le Chen. Both uniform upper bounds except on an exponentially small event. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelConstants
public import TetrominoDeposition.Shells.Interior.SepWidth
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)

def Limits (v u b y W L : ℝ) (X : AxisZ) : Prop :=
  (∀ p, Segment u b y (3*W) X p → p.centered v ≤ L) ∧
    ∀ p, Segment u b y (3*W) X p → W ≤ |(p.displacement:ℝ)| → p.centered v ≤ -4*L

lemma band_penalty (A : ℝ) :
    ∃ C d : ℝ, 1 ≤ C ∧ 2 ≤ d ∧
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ u y : ℝ,
      D.P.real {ω | ¬ Limits (D.v 0) u (k*s) y (d*k*D.S.W s)
        (C*k*D.S.B s) (D.f ω)} ≤ Real.exp (-A*k) := by
  obtain ⟨rate,c,R,hl,hc,hR,hE⟩ := errors D
  obtain ⟨K,hK,hb⟩ := record_bound hc hR A
  obtain ⟨C,d,H⟩ := choose_charge hl hc hK
  refine ⟨C,d,H.scale,H.wide,?_⟩
  filter_upwards [eventually_ge_atTop 1,start_union H.wide A] with k hk hu
  filter_upwards [hE,eventually_gt_atTop 0,
    Interior.sep_width D.physical (show (0:ℝ) < 1 by norm_num)] with s he hs hw u y
  rw [one_mul] at hw
  obtain ⟨E⟩ := he u ⌊y⌋
  refine le_trans ?_ (hu (RecordBad E.Z K k) (hb D.clocks hs E k))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have hle (T : Set AxisZ) : D.P (D.f ⁻¹' T) ≤ D.μ T := by
    rw [← D.pres.map_eq]
    exact Measure.le_map_apply D.pres.measurable.aemeasurable _
  refine le_trans (measure_mono_ae ?_) (hle _)
  filter_upwards [D.reg] with ω hω hbad
  change ¬ Limits _ _ _ _ _ _ (D.f ω) at hbad
  by_contra hgood
  have h := D.cut _ hω.1
  have hf (p : History) (hp : Segment u (k*s) y (3*(d*k*D.S.W s)) (D.f ω) p) :
      p.centered (D.v 0) ≤ C*k*D.S.B s ∧
      (d*k*D.S.W s ≤ |(p.displacement:ℝ)| → p.centered (D.v 0) ≤ -4*(C*k*D.S.B s)) := by
    have hx := hp.2.2.2 p.first ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
    rw [← Diameter.splice_start h hp.1] at hx
    have hi := start_idx hw H.wide hx
    have hg : D.f ω ∉ RecordBad E.Z K k (idx D.S s ⌊y⌋ p.start) :=
      fun hm => hgood (mem_iUnion₂.mpr ⟨_,hi,hm⟩)
    obtain ⟨e,hn,hz,ha⟩ := panel_total E hc hs hw hk hω.1 hω.2 h hp hg
    exact charge_bounds hl hc H (D.physical.pos s hs) (zero_lt_one.trans_le hw)
      (Nat.cast_nonneg k) hn hz ha
  exact hbad ⟨fun p hp => (hf p hp).1,fun p hp => (hf p hp).2⟩

end TetrominoDeposition.Shells.Common
