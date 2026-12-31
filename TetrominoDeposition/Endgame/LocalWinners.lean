/-
Le Chen. A common bound on the gain and all winning starts, ties included. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalFlat

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*}
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}
  {w : Ω × Profile ℝ}

lemma gain_band (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w) :
    4*A*D.B t * |D.gain s y w| ≤ band A * z * D.width t := by
  have hb := ht.1
  rw [← abs_of_nonneg (show 0 ≤ 4*A*D.B t by positivity),← abs_mul,abs_le]
  refine ⟨gain_lower hA ht hz hw,?_⟩
  obtain ⟨p,hp,he⟩ := (full_max hw.1 (D.A w.1) s y w.2).1
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ distance p.2.1 y from abs_nonneg _))
    (winner_bound hA ht hz hw hp he)

lemma gain_norm (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w) :
    |D.gain s y w| ≤ band A * D.B t * z := by
  have hb := ht.1
  have h := gain_band hA ht hz hw
  unfold LocalData.width at h
  apply le_of_mul_le_mul_left _ (show 0 < D.B t by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right (show 1 ≤ 4*A by linarith)
    (show 0 ≤ D.B t * |D.gain s y w| by positivity)]

lemma start_stays (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w) (hm : 2*band A*z ≤ m) :
    w ∉ D.exits .start s y (m * D.width t) := by
  rintro ⟨p,hp,he,ho⟩
  apply ho
  change distance p.2.1 y ≤ _
  linarith only [winner_bound hA ht hz hw hp he,gain_lower hA ht hz hw,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ D.width t from sq_nonneg _)]

end TetrominoDeposition.Endgame
