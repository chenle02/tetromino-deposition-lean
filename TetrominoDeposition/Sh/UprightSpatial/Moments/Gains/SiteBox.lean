/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/SiteBox.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Reader
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteMove
public import TetrominoDeposition.Cell.ReplayChance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
open IntegerContacts (continuation redraw_good_prefix)
open Cell (ClockField fieldOf clocksOf restart_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas redrawChance level_bound)
open Cell.SpatialTest (IsLocal)
open Cell.Redraw (prefixAt)
open Cell.BoxRedraw (strip redraw)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {N : Ω → Counts}

lemma site_prob (hc : Clocks μ N) {s t : Time} (hst : s ≤ t)
    (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) (U : Set Ω) :
    (∫⁻ w in U, siteWeight (N w) t s n a h i ∂μ) =
      μ {w | w ∈ U ∧ atSite (N w) t s n a h i} := by
  have hm : NullMeasurableSet {w | atSite (N w) t s n a h i} μ :=
    counted_null hc hst n a h i
  have eq : (fun w => siteWeight (N w) t s n a h i) =
      {w | atSite (N w) t s n a h i}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext w
    exact (Set.indicator_comp_right N (s := {x | atSite x t s n a h i})
      (g := fun _ => (1 : ℝ≥0∞)) (x := w)).symm
  rw [eq, lintegral_indicator₀ (hm.mono Measure.restrict_le_self), setLIntegral_const,
    one_mul, Measure.restrict_apply₀ (hm.mono Measure.restrict_le_self), Set.inter_comm _ U]
  rfl

/-- The local box may be centred anywhere. The same i is charged before and
after the redraw, and the prefix gate G is retained on the right. -/
lemma site_box (hc : MarkedClocks 1 μ N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) {S : Set ℤ} {u v s t : Time}
    (huv : u ≤ v) (hvs : v ≤ s) (hst : s ≤ t)
    {h d H : ℝ} (hH : h + 2 * d ≤ H)
    {F Φ D G : Set ClockField} (hF : MeasurableSet F) (hsub : F ⊆ Φ)
    (hΦ : IsLocal (strip S u v) Φ) (hD : MeasurableSet D) (hG : MeasurableSet G)
    (half : ∀ x ∈ F, redrawChance μ N (fun _ => full) S u v D x ≤ 1/2)
    (hclose : ∀ᵐ w ∂μ.prod μ,
      let x := fieldOf (N w.1) full
      let y := redraw S u v x (fieldOf (N w.2) full)
      x ∈ F → y ∉ D → ∀ j, |continuation (countsOf y) s j - continuation (N w.1) s j| ≤ d)
    (n : ℕ) (a i : ℤ) :
    (∫⁻ w in {w | fieldOf (N w) full ∈ F ∧ prefixAt s (fieldOf (N w) full) ∈ G},
      siteWeight (N w) t s n a h i ∂μ) ≤
    2 * (μ {w | fieldOf (N w) full ∈ Φ} *
      ∫⁻ w in {w | prefixAt s (fieldOf (N w) full) ∈ G}, siteWeight (N w) t s n a H i ∂μ) := by
  rw [site_prob hc.1 hst, site_prob hc.1 hst]
  obtain ⟨E,mE,hE⟩ := counted_reader hst n a h i
  obtain ⟨E',mE',hE'⟩ := counted_reader hst n a H i
  let X := clocksOf N (fun _ => full)
  let Y := fun w : Ω × Ω => redraw S u v (X w.1) (X w.2)
  let T := prefixAt s ⁻¹' G
  let U := T ∩ countsOf ⁻¹' E
  let V := T ∩ countsOf ⁻¹' E'
  have mT : MeasurableSet T := restart_meas (fun _ => s) hG
  have mU : MeasurableSet U := mT.inter (countsOf_meas mE)
  have mV : MeasurableSet V := mT.inter (countsOf_meas mE')
  have step : ∀ᵐ w ∂μ.prod μ, X w.1 ∈ U → X w.1 ∈ F → Y w ∉ D → Y w ∈ V := by
    filter_upwards [redraw_good_prefix hc S huv hvs t, hclose] with w hw hd hu hf hy
    obtain ⟨hn,hm,hprefix,e⟩ := hw
    have ex : countsOf (X w.1) = N w.1 := countsOf_field hn.1 full
    have old : countsOf (X w.1) ∈ E := hu.2
    rw [ex] at old
    refine ⟨?_, (hE' _ hm).mpr (site_move hp hs hn hm e hst (hd hf hy) hH
      ((hE _ hn).mp old))⟩
    change prefixAt s (Y w) ∈ G
    change prefixAt s (X w.1) = prefixAt s (Y w) at hprefix
    rw [← hprefix]
    exact hu.1
  have main := level_bound hc huv mU hF hD mV hΦ half step
  refine (measure_mono_ae ?_).trans (main.trans ?_)
  · filter_upwards [(depth_and_good hc.1).2] with w hw hz
    have ex : countsOf (X w) = N w := countsOf_field hw.1 full
    refine ⟨⟨⟨hz.1.2, ?_⟩, hsub hz.1.1⟩, hz.1.1⟩
    change countsOf (X w) ∈ E
    rw [ex]
    exact (hE _ hw).mpr hz.2
  · refine mul_le_mul_right (mul_le_mul_right (measure_mono_ae ?_) _) _
    filter_upwards [(depth_and_good hc.1).2] with w hw hz
    have ex : countsOf (X w) = N w := countsOf_field hw.1 full
    have hz' : countsOf (X w) ∈ E' := hz.2
    rw [ex] at hz'
    exact ⟨hz.1, (hE' _ hw).mp hz'⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
