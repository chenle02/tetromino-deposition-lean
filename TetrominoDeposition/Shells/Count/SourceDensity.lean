/-
Le Chen. Singleton output density with all auxiliary data preserved. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Draw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

open Common (source single)
open Insertion (Request Reader Rule OutputLaw mass changed uniforms)

universe u

lemma source_density {μ : Measure AxisZ} [IsProbabilityMeasure μ] {read : Reader}
    {k : Request → Rule} {q : Request} {s K : ℝ} (hK : 1 ≤ K)
    (hm : K⁻¹ ≤ (mass μ read q).toReal)
    (hl : OutputLaw.{u} μ read k (single q) (source s) Finset.univ)
    (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (g : AxisZ × Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, g (Prod.map (changed read k (single q) (source s) Finset.univ) id w)
      ∂(μ.prod (uniforms Unit)).prod ν) ≤ ENNReal.ofReal K * ∫⁻ w, g w ∂μ.prod ν := by
  have hn : mass μ read q ≠ ∞ := by
    unfold mass Insertion.localLaw
    exact measure_ne_top _ _
  have h : (mass μ read q)⁻¹ ≤ ENNReal.ofReal K := by
    rw [ENNReal.inv_le_iff_inv_le,← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans_le hK)]
    exact (ENNReal.ofReal_le_ofReal hm).trans_eq (ENNReal.ofReal_toReal hn)
  have hp := (hl.2.2.2.2 Y ν).2 g hg
  simp only [Fintype.prod_unique,single] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right h bot_le)

end TetrominoDeposition.Shells.Count
