/-
Le Chen. A2 (AffineEnds), part 4: the horizon scale and clause 2 of `EndEstimate`
(E:power-affine-ends). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Window

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

/-- From A1's hypotheses on the mean, by: D ≥ 1 from sticky time α on, and D → ∞. -/
lemma horizon {u ν h : ℝ} (hP : Paths X u ν h) :
    (∀ T, (X.α : ℝ) ≤ T → 1 ≤ D X u T) ∧ Tendsto (D X u) atTop atTop := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hP
  have hAT := affineTimes _ h1 h2 h3 h4
  have hα := X.pos
  refine ⟨fun T hT => hAT.1 (T / X.α) ((le_div_iff₀ hα).2 (by linarith)), ?_⟩
  exact hAT.2.2.2.1.comp (tendsto_id.atTop_div_const hα)

lemma good_prod (μ : Measure (Profile ℝ)) [SFinite μ] :
    ∀ᵐ z ∂(μ.prod X.law), good (X.N z.2) :=
  Measure.quasiMeasurePreserving_snd.ae (depth_and_good X.clocks.1).2

/-- Clause 2 of `EndEstimate`. -/
lemma upper_clause {e u ν h : ℝ} (hP : Paths X u ν h) {μ : Measure (Profile ℝ)}
    [IsProbabilityMeasure μ] (hI : SlopeInvariant X e μ) (hS : SpatialMean μ) :
    ∀ A : ℝ, 0 < A → ∃ R : ℝ → Profile ℝ × Ω → ℝ,
      Tendsto (fun T => ∫ z, |R T z| ∂(μ.prod X.law)) atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, Integrable (R T) (μ.prod X.law) ∧
        ∀ᵐ z ∂(μ.prod X.law), ∀ x y : ℤ, box ν A T (D X u T) x y →
          ∀ q, X.HasScore 0 T e x y z.2 q →
            (q - T * X.speed e) / D X u T ≤ Y X e u ν T z + R T z := by
  intro A hA
  obtain ⟨hD1, hD⟩ := horizon hP
  have hα := X.pos
  refine ⟨err X e u ν A, ?_, ?_⟩
  · have hlim := window_limit (S := fun m => ∫ P, wmax P m ∂μ) hS.2 hD hA
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (X.α : ℝ)] with T hT
    have hD0 : 0 < D X u T := by linarith [hD1 T hT]
    rw [← (integrable_err (u := u) (ν := ν) (A := A) hI hS (by linarith)).2]
    exact integral_congr_ae (Eventually.of_forall fun z => (abs_of_nonneg (err_nonneg X hD0 z)).symm)
  · filter_upwards [eventually_ge_atTop (X.α : ℝ)] with T hT
    have hD0 : 0 < D X u T := by linarith [hD1 T hT]
    refine ⟨(integrable_err hI hS (by linarith)).1, ?_⟩
    filter_upwards [good_prod μ] with z hn
    intro x y hb q hq
    exact score_le_Y_add_err X hn hD0 hb hq

end Rays.Ends

end TetrominoDeposition.Speed
