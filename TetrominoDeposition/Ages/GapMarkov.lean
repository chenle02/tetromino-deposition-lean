/-
Le Chen. Uniform tightness of the fitted slopes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
public import TetrominoDeposition.Ages.GapJensenBound
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

lemma gap_markov {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {F : S → ℝ} (hi : Integrable F μ) (he : 0 < ε)
    (hm : (∫ z, |F z| ∂μ) ≤ ε*δ) :
    μ.real {z | ε < |F z|} ≤ δ := by
  refine le_of_mul_le_mul_left ?_ he
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi.abs ε).trans hm)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun z hx => (show ε < |F z| from hx).le) he.le

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma slope_tight (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ν.real {P | M < |Y.S n P|} ≤ δ := by
  have hν := G.limit.1
  have hD := G.hD
  refine ⟨3*G.D/δ,by positivity,?_⟩
  intro n
  refine gap_markov (gap_slope_integrable G.inv _ _) (by positivity) ?_
  rw [div_mul_cancel₀ _ hd.ne']
  exact Y.mean_slope G n

end GapRow

end Diagram

end TetrominoDeposition.Ages
