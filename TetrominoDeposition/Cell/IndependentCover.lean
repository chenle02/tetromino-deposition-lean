/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.FiniteCover
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ℝ} {Y : ℤ → Ω → ℝ} {C : ℝ}

/-- Conditional on the displayed factor laws and covering inequality,
no independence between two different spatial indices is needed. -/
lemma independent_cover {U V G : ℤ → Ω → ℝ} {W Z : Ω → ℝ}
    (hx : Integrable X P) (hn : ∀ ω, 0 ≤ X ω)
    (hu : ∀ i ω, 0 ≤ U i ω) (hv : ∀ i ω, 0 ≤ V i ω)
    (hl : ∀ i, IdentDistrib (U i) (G i) P P)
    (hr : ∀ i, IdentDistrib (V i) Z P P) (hi : ∀ i, IndepFun (U i) (V i) P)
    (hw : Integrable W P) (hz : Integrable Z P) (hp : ∀ ω, 0 ≤ Z ω)
    (hgn : ∀ i ω, 0 ≤ G i ω)
    (hb : ∀ᵐ ω ∂P, ∀ s : Finset ℤ, ∑ i ∈ s, G i ω ≤ W ω)
    (he : ∀ᵐ ω ∂P, ∃ i, X ω ≤ U i ω * V i ω) :
    (∫ ω, X ω ∂P) ≤ (∫ ω, W ω ∂P) * (∫ ω, Z ω ∂P) := by
  have hg (i : ℤ) : Integrable (G i) P := by
    refine hw.mono' (hl i).aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_of_nonneg (hgn _ _)]
    simpa using hω {i}
  have hf i := (hl i).integrable_iff.mpr (hg i)
  have hj i := (hr i).integrable_iff.mpr hz
  refine integral_cover hx hn (Y:=fun i ω => U i ω * V i ω)
    (fun i => (hi i).integrable_mul (hf i) (hj i))
    (fun i ω => mul_nonneg (hu i ω) (hv i ω)) he ?_
  intro s
  have hs := integral_mono_ae (integrable_finsetSum s (fun i _ => hg i))
    hw (hb.mono fun _ h => h s)
  rw [integral_finsetSum _ (fun i _ => hg i)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (integral_nonneg hp))
  rw [Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [(hi i).integral_fun_mul_eq_mul_integral (hf i).aestronglyMeasurable
      (hj i).aestronglyMeasurable,(hl i).integral_eq,(hr i).integral_eq])

end TetrominoDeposition.Cell
