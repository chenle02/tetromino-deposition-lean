/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FailureCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma section_cost {U : Set (Ω × S)} (hm : NullMeasurableSet U (P.prod Q)) (he : 0 ≤ e)
    (h : ∀ᵐ ω ∂P, Q.real (Prod.mk ω ⁻¹' U) ≤ e) : (P.prod Q).real U ≤ e := by
  have hu : P.prod Q U ≤ ∫⁻ _ : Ω, ENNReal.ofReal e ∂P := by
    rw [Measure.prod_apply₀ hm]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with ω hω
    exact (ofReal_measureReal (μ:=Q) (s:=Prod.mk ω ⁻¹' U)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hω)
  simp only [lintegral_const,measure_univ,mul_one] at hu
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal he)

lemma cost_sections {F : Ω → Prop} {G : Ω × S → Prop}
    (hm : NullMeasurableSet {ω | ¬ G ω} (P.prod Q))
    (h : WithinCost P c F) (he : 0 ≤ e)
    (hu : ∀ᵐ ω ∂P, F ω → WithinCost Q e (fun y => G (ω,y))) :
    WithinCost (P.prod Q) (c+e) G := by
  let D := toMeasurable P {ω | ¬ F ω}
  have hmD : MeasurableSet D := measurableSet_toMeasurable _ _
  have hd : (P.prod Q).real (Prod.fst ⁻¹' D) ≤ c := by
    rw [measurePreserving_fst.measureReal_preimage hmD.nullMeasurableSet,
      measureReal_def]
    unfold D
    rw [measure_toMeasurable]
    exact h
  let B := {ω | ¬ G ω} \ (Prod.fst ⁻¹' D)
  have hb : (P.prod Q).real B ≤ e := by
    apply section_cost (hm.diff (measurable_fst hmD).nullMeasurableSet) he
    filter_upwards [hu] with ω hω
    by_cases hh : F ω
    · refine le_trans (measureReal_mono ?_) (hω hh)
      exact fun _ hx => hx.1
    have hD : ω ∈ D := subset_toMeasurable _ _ hh
    rw [show Prod.mk ω ⁻¹' B = ∅ from eq_empty_of_forall_notMem fun y hy => hy.2 hD,
      measureReal_empty]
    exact he
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hd hb))
  exact fun _ hw => or_iff_not_imp_left.mpr fun he' => ⟨hw,he'⟩

end Chord

end TetrominoDeposition.Cell
