/-
Le Chen. Outside a rare local set of fields, fresh clocks near the centre of a slab give the
wanted local event with nearly its full probability. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabWinSet

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest BoxRedraw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {a s : Time}

lemma zero_sites : SitePaths (0 : ClockField) := fun _ => ⟨rfl,monotone_const,.const⟩

/-- A smaller redraw read in a larger box, from the clocks x in that box only. -/
lemma region_twice {S S' : Set ℤ} (has : a ≤ s) {x y : ClockField} (hx : SitePaths x)
    (hy : SitePaths y) :
    region (strip S a s) (redraw S' a s (redraw S a s 0 x) y) =
      region (strip S a s) (redraw S' a s x y) := by
  have hz : SitePaths (redraw S a s 0 x) := redraw_sites has zero_sites hx
  refine region_congr fun p hp u v h₁ h₂ h₃ => ?_
  by_cases hp' : p.1 ∈ S'
  · have e₁ := redraw_inside has hz hy hp' h₁ (h₂.trans h₃)
    have e₂ := redraw_inside has hz hy hp' (h₁.trans h₂) h₃
    have e₃ := redraw_inside has hx hy hp' h₁ (h₂.trans h₃)
    have e₄ := redraw_inside has hx hy hp' (h₁.trans h₂) h₃
    have := (hy p).2.1 h₁
    have := (hy p).2.1 h₂
    omega
  · rw [redraw_off (hz p).1 hp', redraw_off (hz p).1 hp', redraw_off (hx p).1 hp',
      redraw_off (hx p).1 hp']
    have e₁ := redraw_inside has zero_sites hx hp h₁ (h₂.trans h₃)
    have e₂ := redraw_inside has zero_sites hx hp (h₁.trans h₂) h₃
    have := (hx p).2.1 h₁
    have := (hx p).2.1 h₂
    omega

theorem fresh_bound (h : MarkedClocks α P N B) (has : a ≤ s) {S S' : Set ℤ}
    {F V : Set ClockField} (hF : IsLocal (strip S' a s) F) (hV : IsLocal (strip S a s) V)
    {e q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (h₁ : ENNReal.ofReal (q + r) ≤ P {ω | fieldOf (N ω) (B ω) ∈ F})
    (h₂ : P {ω | fieldOf (N ω) (B ω) ∈ V} ≤ ENNReal.ofReal e) :
    ∃ U : Set ClockField, IsLocal (strip S a s) U ∧
      P {ω | fieldOf (N ω) (B ω) ∈ U} ≤ ENNReal.ofReal (e / r) ∧
      ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∉ U → ENNReal.ofReal q ≤
        P {ω' | redraw S' a s (fieldOf (N ω) (B ω)) (fieldOf (N ω') (B ω')) ∈ F \ V} := by
  have m := clocks_meas h
  let E : Set (ClockField × Ω) := {p | redraw S' a s p.1 (clocksOf N B p.2) ∈ V}
  have hE : MeasurableSet E := ((redraw_meas S' a s).comp
    (measurable_fst.prodMk (m.comp measurable_snd))) hV.measurableSet
  let g : ClockField → ℝ≥0∞ := fun x => P (Prod.mk x ⁻¹' E)
  have hg : Measurable g := measurable_measure_prodMk_left hE
  have sites : ∀ᵐ ω ∂P, SitePaths (clocksOf N B ω) :=
    (regular_ae h.1).mono fun ω hn => field_sites hn (B ω)
  let U : Set ClockField := {x | ENNReal.ofReal r ≤ g (redraw S a s 0 x)}
  have same : ∀ᵐ ω ∂P, g (redraw S a s 0 (clocksOf N B ω)) = g (clocksOf N B ω) := by
    filter_upwards [sites] with ω hx
    refine measure_congr ?_
    filter_upwards [sites] with ω' hy
    exact hV.agree (region_twice (S' := S') has hx hy)
  have int : ∫⁻ ω, g (clocksOf N B ω) ∂P = P {ω | clocksOf N B ω ∈ V} := by
    have e₁ := congrArg (fun ρ => ρ V) (redraw_law h S' has)
    have m₂ : Measurable fun w : Ω × Ω => redraw S' a s (clocksOf N B w.1) (clocksOf N B w.2) :=
      (redraw_meas S' a s).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
    rw [Measure.map_apply m₂ hV.measurableSet, Measure.map_apply m hV.measurableSet,
      Measure.prod_apply (m₂ hV.measurableSet)] at e₁
    exact e₁
  refine ⟨U,⟨{o | ENNReal.ofReal r ≤ g (join S a s (region (outside S a s) 0,o))},
    measurableSet_le measurable_const
      (hg.comp ((join_meas S a s).comp (measurable_const.prodMk measurable_id))),rfl⟩,?_,?_⟩
  · have e₁ : P {ω | clocksOf N B ω ∈ U} ≤ P {ω | ENNReal.ofReal r ≤ g (clocksOf N B ω)} := by
      refine measure_mono_ae ?_
      filter_upwards [same] with ω hω hU
      change ENNReal.ofReal r ≤ g (clocksOf N B ω)
      rw [← hω]; exact hU
    refine e₁.trans ?_
    rw [ENNReal.ofReal_div_of_pos hr, ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.ofReal_pos.2 hr).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (mul_meas_ge_le_lintegral (hg.comp m) _).trans (int.trans_le h₂)
  · filter_upwards [same,sites] with ω hω hx hU
    have g₁ : g (clocksOf N B ω) ≤ ENNReal.ofReal r := by
      rw [← hω]; exact (not_le.1 hU).le
    have g₂ : P {ω' | clocksOf N B ω' ∈ F} =
        P {ω' | redraw S' a s (clocksOf N B ω) (clocksOf N B ω') ∈ F} := by
      refine measure_congr ?_
      filter_upwards [sites] with ω' hy
      exact (hF.agree (region_redraw has hx hy)).symm
    have g₃ : ENNReal.ofReal q + ENNReal.ofReal r ≤
        P {ω' | redraw S' a s (clocksOf N B ω) (clocksOf N B ω') ∈ F \ V} + ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add hq hr.le]
      refine h₁.trans (g₂.trans_le ?_)
      refine le_trans (measure_mono fun ω' hω' => ?_)
        ((measure_union_le _ (Prod.mk (clocksOf N B ω) ⁻¹' E)).trans (add_le_add le_rfl g₁))
      by_cases c : redraw S' a s (clocksOf N B ω) (clocksOf N B ω') ∈ V
      · exact .inr c
      · exact .inl ⟨hω',c⟩
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 g₃

end TetrominoDeposition.Cell.Slab
