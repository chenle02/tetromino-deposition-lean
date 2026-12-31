/-
Le Chen. The diameter bound of the stationary axis read on the clocks of the price
family, for a fixed list. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsNear
public import TetrominoDeposition.Exchange.CommonTransfer
public import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells
open Graphical (Counts Time good)
open Cell.Chord (Film frames flags)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- `film_slab` for any property of the axis. -/
lemma film_axis {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hρ : MarkedClocks α ρ frames flags) (hor : Time) (T : Cell.AxisZ → Prop) :
    ρ {f | ¬ ∃ Y, Shifted (frames f) (flags f) hor Y ∧ T Y} ≤
      (ρ.prod ρ) {w | ¬ T (Prod.map half half w)} := by
  obtain ⟨Φ,hΦ,he⟩ := film_shift hρ (-(hor:ℝ)) 0
  set A := {f | ¬ ∃ Y, Shifted (frames f) (flags f) hor Y ∧ T Y} with hA
  set E := {w | ¬ T (Prod.map half half w)} with hE
  have h1 : ρ A = (ρ.prod ρ) (univ ×ˢ A) := by rw [Measure.prod_prod,measure_univ,one_mul]
  have h2 : (ρ.prod ρ) (Φ ⁻¹' E) ≤ (ρ.prod ρ) E := by
    calc _ ≤ (ρ.prod ρ) (Φ ⁻¹' toMeasurable (ρ.prod ρ) E) :=
          measure_mono (preimage_mono (subset_toMeasurable _ _))
      _ = _ := by rw [hΦ.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
          measure_toMeasurable]
  rw [h1]
  refine (measure_mono_ae ?_).trans h2
  filter_upwards [he] with w hw hwA
  intro hT
  refine hwA.2 ⟨_,fun t ht i e => ?_,hT⟩
  rw [hw.2 (t+hor) i e]
  have e1 : t+(hor:ℝ)+-(hor:ℝ) = t := by ring
  rw [e1,add_zero]
  simp only [Launch,ite_eq_right ht.not_gt]
  rfl

/-- The bound for the clocks of the family. -/
lemma tight_prob (hN : MarkedClocks α P N B) {hor : Time} {β w u : ℝ} {l : Ordered.Offers}
    (hU : Diameter.Uniform ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) u
      (Diameter.Wide 0 hor β w (.free l.site))) :
    P {ω | ¬ Tight (N ω) (B ω) hor β w l} ≤ ENNReal.ofReal u := by
  obtain ⟨ρ,hρp,hρ,-⟩ := Cell.Chord.build_model hN
  obtain ⟨f,hf,he⟩ := Cell.Chord.onto_model hN hρ
  have hread : ∀ᵐ ω ∂P, frames (f ω) = N ω ∧ flags (f ω) = B ω := by
    filter_upwards [he] with ω hω
    exact ⟨congrArg Prod.fst hω,congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) hω⟩
  have hm : Measurable half := Cell.stored_meas hρ
  have hlaw : P.map (Cell.stored N B) = ρ.map half := by
    rw [← hf.map_eq,Measure.map_map hm hf.measurable]
    refine Measure.map_congr ?_
    filter_upwards [hread] with ω hω
    change Cell.stored N B ω = Cell.stored frames flags (f ω)
    simp only [Cell.stored,Function.comp,Cell.clocksOf,hω.1,hω.2]
  -- the bound on the film
  have h1 : (ρ.prod ρ) {z | ¬ ¬ Diameter.Wide 0 hor β w (.free l.site) l.offer
      (Prod.map half half z)} ≤ ENNReal.ofReal u := by
    obtain ⟨A,hA,hA',hA'',-⟩ := hU
    have h2 := hA'' l.offer
    have hs : MeasurableSet {X | (l.offer,X) ∈ A} := measurable_prodMk_left hA
    rw [hlaw,Measure.map_prod_map _ _ hm hm] at h2
    have h3 : ((ρ.prod ρ).map (Prod.map half half)) {X | (l.offer,X) ∈ A} ≤ ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ {X | (l.offer,X) ∈ A})]
      exact ENNReal.ofReal_le_ofReal h2
    rw [Measure.map_apply (hm.prodMap hm) hs] at h3
    refine le_trans (measure_mono_ae ?_) h3
    filter_upwards [LineInput.stored_pair hρ] with z hz h4
    exact (hA' _ hz.1 hz.2 l.offer).mpr (not_not.mp h4)
  refine le_trans ?_ ((film_axis hρ hor fun Y =>
    ¬ Diameter.Wide 0 hor β w (.free l.site) l.offer Y).trans h1)
  set A := {f | ¬ ∃ Y, Shifted (frames f) (flags f) hor Y ∧
    ¬ Diameter.Wide 0 hor β w (.free l.site) l.offer Y} with hA
  calc _ ≤ P (f ⁻¹' toMeasurable ρ A) := by
        refine measure_mono_ae ?_
        filter_upwards [hread] with ω hω hb
        refine subset_toMeasurable ρ A ?_
        change ¬ ∃ Y, Shifted (frames (f ω)) (flags (f ω)) hor Y ∧ _
        rw [hω.1,hω.2]
        exact hb
    _ = _ := by rw [hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
        measure_toMeasurable]

end TetrominoDeposition.Exchange
