/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeStrips

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

lemma unit_tilt (hc : MarkedClocks α P N M) (b w : ℝ) :
    velocity P N (marks ∘ M) w ≤ velocity P N (marks ∘ M) b+|w-b| := by
  have h := (le_abs_self _).trans ((sharp_tilt hc w b).trans
    (mul_le_of_le_one_left (abs_nonneg _) α.2.2))
  linarith only [h]

lemma supported_bound (hc : MarkedClocks α P N M)
    (hs : supportedAt (velocity P N (marks ∘ M)) b ν) : |ν| ≤ 1 := by
  have hl := (hs (b-1)).trans (unit_tilt hc b (b-1))
  have hr := (hs (b+1)).trans (unit_tilt hc b (b+1))
  rw [show b-1-b = -1 by ring,abs_neg,abs_one] at hl
  rw [show b+1-b = 1 by ring,abs_one] at hr
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩

lemma tolerance_above (hc : MarkedClocks α P N M)
    (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q L D h)
    (hw : |w| < a) (hl : 1 ≤ X) (hu : X ≤ L) :
    velocity P N (marks ∘ M) w ≤ pieceTolerance L (A*h) X := by
  have h₁ := unit_tilt hc 0 w
  rw [sub_zero] at h₁
  have h₂ := strip_lower hf.time hl hu (hf.length.trans hf.ceiling) hf.height hf.ord.big
  exact h₁.trans ((add_le_add_right hw.le _).trans (hf.velocity.trans
    ((le_mul_of_one_le_right (tp_pos hf.time _).le
      (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4))).trans h₂)))

end Chord

end TetrominoDeposition.Cell
