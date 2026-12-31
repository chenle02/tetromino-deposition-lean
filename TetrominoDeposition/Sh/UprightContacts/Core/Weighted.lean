/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Weighted.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Cumulative
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Cell.SiteRedrawWeight

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (Bits ClockField fieldOf clocksOf clocks_meas restart_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas redrawChance level_weight)
open Cell.SpatialTest (IsLocal)
open Cell.Redraw (prefixAt)
open Cell.BoxRedraw (strip redraw)

/-- For any prefix gate G, pay for success on the largest-failure event F.
Only the local event Φ containing F is needed on the right. The integral
there still contains G, so changing centres with the prefix is allowed. -/
lemma weighted_redraw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} (hc : MarkedClocks 1 μ N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) {S : Set ℤ} {u v s t : Time}
    (huv : u ≤ v) (hvs : v ≤ s) (hs0 : 0 < s) (hst : s ≤ t)
    {h d H : ℝ} (hH : h + 2 * d ≤ H)
    {F Φ D G : Set ClockField} (hF : MeasurableSet F) (hsub : F ⊆ Φ)
    (hΦ : IsLocal (strip S u v) Φ) (hD : MeasurableSet D) (hG : MeasurableSet G)
    (half : ∀ x ∈ F, redrawChance μ N (fun _ => full) S u v D x ≤ 1/2)
    (hclose : ∀ᵐ w ∂μ.prod μ,
      let x := fieldOf (N w.1) full
      let y := redraw S u v x (fieldOf (N w.2) full)
      x ∈ F → y ∉ D → ∀ i, |continuation (countsOf y) s i - continuation (N w.1) s i| ≤ d)
    (A B : Sources) (a : ℤ) (k : ℕ) :
    (∫⁻ w in {w | fieldOf (N w) full ∈ F ∧ prefixAt s (fieldOf (N w) full) ∈ G},
      weight (N w) t A B a h k s ∂μ) ≤
    2 * (μ {w | fieldOf (N w) full ∈ Φ} *
      ∫⁻ w in {w | prefixAt s (fieldOf (N w) full) ∈ G}, weight (N w) t A B a H k s ∂μ) := by
  obtain ⟨f,mf,ef⟩ := weight_reader hp hs t A B a h k s hs0 hst
  obtain ⟨g,mg,eg⟩ := weight_reader hp hs t A B a H k s hs0 hst
  let X := clocksOf N (fun _ => full)
  let Y := fun w : Ω × Ω => redraw S u v (X w.1) (X w.2)
  let T := prefixAt s ⁻¹' G
  have mX : Measurable X := clocks_meas hc
  have mT : MeasurableSet T := restart_meas (fun _ => s) hG
  let f' := T.indicator (f ∘ countsOf)
  let g' := T.indicator (g ∘ countsOf)
  have mf' : Measurable f' := (mf.comp countsOf_meas).indicator mT
  have mg' : Measurable g' := (mg.comp countsOf_meas).indicator mT
  have step : ∀ᵐ w ∂μ.prod μ, X w.1 ∈ F → Y w ∉ D → f' (X w.1) ≤ g' (Y w) := by
    filter_upwards [redraw_good_prefix hc S huv hvs t, hclose] with w hw hd h1 h2
    obtain ⟨hn,hm,hprefix,e⟩ := hw
    by_cases hg : X w.1 ∈ T
    · have hg' : Y w ∈ T := by
        change prefixAt s (Y w) ∈ G
        change prefixAt s (X w.1) = prefixAt s (Y w) at hprefix
        rw [← hprefix]
        exact hg
      have ex : countsOf (X w.1) = N w.1 := countsOf_field hn.1 full
      unfold f' g'
      rw [indicator_of_mem hg, indicator_of_mem hg', Function.comp_apply, Function.comp_apply,
        ex, ef _ hn, eg _ hm]
      exact e.weight_le hp hs hn hm (hd h1 h2) hH hst A B a k
    · rw [show f' (X w.1) = 0 from indicator_of_notMem hg _]
      exact bot_le
  have main := level_weight hc huv mf' mg' hF hD hΦ half step
  have eq : Φ ∩ F = F := inter_eq_right.mpr hsub
  rw [eq] at main
  calc
    _ = ∫⁻ w, F.indicator f' (X w) ∂μ := by
      change (∫⁻ w in X ⁻¹' (F ∩ T), weight (N w) t A B a h k s ∂μ) = _
      rw [← lintegral_indicator (mX (hF.inter mT))]
      refine lintegral_congr_ae ?_
      filter_upwards [(depth_and_good hc.1).2] with w hw
      have ex : countsOf (X w) = N w := countsOf_field hw.1 full
      by_cases h1 : X w ∈ F
      · rw [indicator_of_mem h1]
        by_cases h2 : X w ∈ T
        · rw [indicator_of_mem (show w ∈ X ⁻¹' (F ∩ T) from ⟨h1,h2⟩)]
          unfold f'
          rw [indicator_of_mem h2, Function.comp_apply, ex, ef _ hw]
        · rw [indicator_of_notMem (show w ∉ X ⁻¹' (F ∩ T) from fun h => h2 h.2)]
          exact (indicator_of_notMem h2 _).symm
      · rw [indicator_of_notMem h1, indicator_of_notMem (show w ∉ X ⁻¹' (F ∩ T) from fun h => h1 h.1)]
    _ ≤ 2 * (μ {w | X w ∈ Φ} * ∫⁻ w, g' (X w) ∂μ) := main
    _ = _ := by
      have e : (∫⁻ w, g' (X w) ∂μ) =
          ∫⁻ w in X ⁻¹' T, weight (N w) t A B a H k s ∂μ := by
        rw [← lintegral_indicator (mX mT)]
        refine lintegral_congr_ae ?_
        filter_upwards [(depth_and_good hc.1).2] with w hw
        have ex : countsOf (X w) = N w := countsOf_field hw.1 full
        unfold g'
        by_cases h2 : X w ∈ T
        · rw [indicator_of_mem h2, indicator_of_mem (show w ∈ X ⁻¹' T from h2), Function.comp_apply, ex, eg _ hw]
        · rw [indicator_of_notMem h2, indicator_of_notMem (show w ∉ X ⁻¹' T from h2)]
      exact congrArg (fun z => 2 * (μ {w | X w ∈ Φ} * z)) e

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
