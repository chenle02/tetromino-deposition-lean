/-
Le Chen. Summing the prefix estimate against a linear spatial penalty. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Transfer
public import TetrominoDeposition.Ages.TransferConeCover
public import TetrominoDeposition.Ages.TransferConeSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u p τ B w : ℝ}

/-- Translate the deterministic terminal back to the origin, so each box
can be compared with the same family of tails. -/
lemma transfer_to_zero (h : LineInput.{v}) (hk : X.KernelInput)
    (hp : 0 ≤ p) (ht : 0 ≤ τ) {i : ℤ}
    (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ w → 3/4 ≤ X.law.real (X.success 0 τ u B x 0))
    (F : Finset ℤ) (hF : ∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ w) (z : ℝ) :
    X.law.real {ω | ∃ x ∈ F, z < X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B} ≤
      4 * X.law.real {ω | z < |X.score 0 (p+τ) u 0 ω - X.mean (p+τ) u|} := by
  obtain ⟨y,hy⟩ := transfer_endpoint h hk hp ht hs F hF
  have hm : MeasurableSet {q : ℝ | z < |q-X.mean (p+τ) u|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have he : X.law.real {ω | z < |X.score 0 (p+τ) u y ω - X.mean (p+τ) u|} =
      X.law.real {ω | z < |X.score 0 (p+τ) u 0 ω - X.mean (p+τ) u|} :=
    congrArg ENNReal.toReal ((X.score_law h 0 (p+τ) u y).measure_mem_eq hm)
  have hn := hy z
  rw [he] at hn
  linarith only [hn, show 0 ≤ X.law.real
    {ω | z < |X.score 0 (p+τ) u 0 ω - X.mean (p+τ) u|} from measureReal_nonneg]

lemma transfer_cone (h : LineInput.{v}) (hk : X.KernelInput) (hb : X.ScoreBounds a c C)
    (hu : |u| ≤ a) (hp : 0 ≤ p) (ht : 0 ≤ τ) {i : ℤ}
    (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ w → 3/4 ≤ X.law.real (X.success 0 τ u B x 0))
    (hw : 0 < w) {z b : ℝ} (hz : 0 < z) (hb' : 0 < b) (m : ℝ) :
    X.law.real {ω | ∃ x : ℤ, z + b*|(x:ℝ)-m| <
      X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B} ≤
      8 * (1/z + 1/(b*w)) * X.fluct (p+τ) u := by
  let E (x : ℤ) (ω : Ω) := z + b*|(x:ℝ)-m| <
    X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B
  obtain ⟨hi,he⟩ := transfer_fluct h hb hu (add_nonneg hp ht) 0
  obtain ⟨hA,hbound⟩ := transfer_cone_series hi
    (Eventually.of_forall fun _ => abs_nonneg _) hz (mul_pos hb' hw)
  rw [he] at hbound
  refine le_trans (transfer_cone_cover hw m E (hA.mul_left 4) ?_) ?_
  · intro j F hF hd
    refine (measureReal_mono ?_).trans (transfer_to_zero h hk hp ht hs F hF (z+j*(b*w)))
    rintro ω ⟨x,hx,hx'⟩
    refine ⟨x,hx,lt_of_le_of_lt (add_le_add le_rfl ?_) hx'⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd x hx) hb'.le
  rw [tsum_mul_left]
  linarith only [hbound]

end TetrominoDeposition.Ages.Diagram
