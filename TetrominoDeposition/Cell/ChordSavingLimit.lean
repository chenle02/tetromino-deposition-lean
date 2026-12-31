/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ChordSaving

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {M : Ω → Bits} {t : Time} {H a w x q K : ℝ} {z : ℤ}

/-- Let the regularization decrease to zero with one multiplier. -/
lemma limit (hq : 0 < q)
    (hu : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → K ∈ usable P N M (powers H K ζ) a q)
    (ht : 1 ≤ (t:ℝ)) (hw : |w| < a) (hx : 0 < x) :
    P.real {ω | x < |scoreError P N M t w z ω|} ≤
      (envelope (powers H K 0) (velocity P N (marks ∘ M)) a w t x/x)^q := by
  have hc : Continuous fun ζ : ℝ =>
      (envelope (powers H K ζ) (velocity P N (marks ∘ M)) a w t x/x)^q := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr hq.le)
    simp only [envelope,durationFactor,powers]
    fun_prop
  refine ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ζ hζ
  exact (hu ζ hζ.1 hζ.2).2 t ht w hw z x hx

end ChordSaving

end TetrominoDeposition.Cell
