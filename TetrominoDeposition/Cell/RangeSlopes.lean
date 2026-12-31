/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LossBoundary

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

/-- w can be used in the tests at duration L and tolerance h. -/
def rangeSlope (v : ℝ → ℝ) (a b L h R w : ℝ) :=
  |w| < a ∧ edgeDist a b ≤ R^5*edgeDist a w ∧
    width v a L w h ≤ R^5*width v a L b h

lemma own_slope (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hR : 1 ≤ R) :
    rangeSlope v a b L h R b := by
  have h₁ : 1 ≤ R^5 := one_le_pow₀ hR
  have hw := (div_pos hh ((abs_nonneg b).trans_lt hb)).le.trans (width_lower hv hf hb hL hh)
  exact ⟨hb,le_mul_of_one_le_left (edge_pos hb).le h₁,le_mul_of_one_le_left hw h₁⟩

lemma widen_four (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hL : 0 < L) (hh : 0 < h) :
    width v a L w h ≤ 4 * width v a L w (h/4) := by
  have hi := width_scale hv hf hw hL (by positivity : 0 < h/4) (by norm_num : (0:ℝ) < 4)
  rw [show 4*(h/4) = h by ring] at hi
  exact (width_mono hv hf hw hL hh (by linarith : L ≤ 4*L) le_rfl).trans_eq hi

lemma range_multiple (hr : 10000 ≤ R) (hk : p ≤ R^4) : 2052*(1+p) ≤ R^5 := by
  have h₁ : 1 ≤ R^4 := one_le_pow₀ (by linarith)
  rw [pow_succ R 4]
  linarith only [h₁,hk,mul_le_mul_of_nonneg_left hr (zero_le_one.trans h₁)]

end Chord

end TetrominoDeposition.Cell
