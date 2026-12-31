/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeTests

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

/-- Test at a level strictly above the error. This handles equality
at every loss threshold without a case split on integral values. -/
lemma full_gain {F : Finset ℝ} (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (ht : RangeTests v a b L h R F) (hh : 0 < h) (he : 0 ≤ e)
    (hr : e+2*h ≤ R^4*h) (hg : ∀ w ∈ F, tiltGain v b w L X ≤ e) :
    tiltLoss v a L X b ≤ e+2*h := by
  let k := ⌊e/h⌋₊+2
  have h₀ : (k:ℝ) = (⌊e/h⌋₊:ℝ)+2 := by simp [k]
  have h₁ := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg he hh.le))
  have h₂ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (e/h))
  have h₃ : k*h ≤ e+2*h := by rw [h₀]; linarith only [h₁]
  have h₄ : e < k*h-h/4 := by rw [h₀]; linarith only [h₂,hh]
  refine le_trans ((loss_iff hv ha).mp ?_) h₃
  exact ht.detect k (by unfold k; omega) ((mul_le_mul_iff_left₀ hh).mp (h₃.trans hr)) X
    fun w hw => (hg w hw).trans_lt h₄

end Chord

end TetrominoDeposition.Cell
