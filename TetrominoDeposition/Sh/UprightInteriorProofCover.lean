/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Convert to a
strict integer budget and deduce the midpoint cover. Adapted from Shells, Interior.Cheap and
MiddleCover.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

open Graphical (Counts Clocks)
open Sh.Upright.Bands (mass face site weight)

universe u

lemma light_of_mass {a b v d : ℝ} {X : AxisZ} {k : ℕ} {J : Set ℤ}
    {W : Sh.Upright.Bands.Weights}
    (hc : Sh.Upright.Bands.Covers a b v d J X W) (hm : mass W < k) :
    Light a b v d J X k := by
  refine ⟨W.1,fun j => face W j,fun j => site W j,fun j => weight W j,
    fun j => hc.1 _ j.isLt,?_,?_⟩
  · rwa [mass,← Fin.sum_univ_eq_sum_range] at hm
  intro p hp
  have hi := hc.2 p ⟨hp.1.1,hp.2⟩ hp.1.2
  rw [← Fin.sum_univ_eq_sum_range] at hi
  exact hi

/-- Same reader as UprightBandsProofSelect. -/
lemma mass_meas : Measurable mass :=
  measurable_from_prod_countable_right fun k =>
    Finset.measurable_sum (Finset.range k) fun i _ => (measurable_pi_apply i).snd.snd.snd

variable {Ω : Type*} [MeasurableSpace Ω] {V : Type u} [MeasurableSpace V]
  {P : Measure V} [IsProbabilityMeasure P] {N : V → Counts}

def BandLight (D : Data Ω) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧
    ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      D.law.real {ω | ¬ Light a (a+t/8) D.v (K*D.B t)
        (siteWindow y (K*D.W t)) (D.read ω) k} ≤ δ

lemma band_light (D : Data Ω) (hn : Clocks P N) (heq : D.μ = BarBand.law P N)
    (hb : Sh.Upright.Bands.Estimate.{u} D.S D.v) : BandLight D := by
  intro K hK δ hδ
  obtain ⟨F,hF,hρ⟩ := hb K hK
  obtain ⟨C,hC,hc⟩ := hρ δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt C
  refine ⟨k,by exact_mod_cast hC.trans hk,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with t hc ht a y
  have hm := hF t ht a y
  have hs : MeasurableSet {X | C < mass (F t a y X)} :=
    measurableSet_lt measurable_const (mass_meas.comp hm.1)
  have hu : D.μ.real {X | C < mass (F t a y X)} ≤ δ := by
    rw [heq]
    exact hc a y V P N hn
  rw [D.transport hs] at hu
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω he
  exact lt_of_not_ge fun h => he (light_of_mass (hm.2.2 _ hω.1) (h.trans_lt hk))

lemma middle_cover (D : Data Ω) (hb : BandLight D)
    (hp : PairControl D.law D.read D.S D.v)
    (hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K) :
    Cover D.μ D.S := by
  intro K hK δ hδ
  have he : 0 < δ/4 := by positivity
  obtain ⟨C,hC,h₁⟩ := band_control D hp K _ hK he
  obtain ⟨k,hk,h₂⟩ := hb C hC _ he
  refine ⟨2*k*k,fun h hh => ?_⟩
  have hε : 0 < δ/4/(2*(k:ℝ)*k) := by positivity
  obtain ⟨b₀,hb₀,h₃⟩ := middle_scale D hl C h _ hC hh hε
  refine ⟨min b₀ 1,lt_min hb₀ zero_lt_one,?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop (0:ℝ)] with t hc hr hn ht b hb a y
  have hB := (D.physical.pos t ht).le
  have hb₁ := mul_le_mul_of_nonneg_right (hb.2.trans (min_le_left _ _)) hB
  have hb₂ := mul_le_of_le_one_left hB (hb.2.trans (min_le_right _ _))
  have h' := mul_pos hh (power_width_pos D.physical ht)
  have H := middle_bound D hk ht (site_finite _ _) he h' le_rfl hb₂
    (hc a y) (fun u => hr u y) (fun m f hfit =>
      D.uniform_wide (hn _ y m f hfit) hb₁ le_rfl hε.le le_rfl)
  rw [show 4*(δ/4) = δ by ring] at H
  exact H

end TetrominoDeposition.Shells.Interior.BarIn
