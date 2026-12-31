/-
Le Chen. A selected start stays close to a winner and has bounded loss. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChoiceTailMean
public import TetrominoDeposition.Ages.WinnerTail
public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {c C u r l D ξ M t : ℝ} {Z : Ω → ℤ}

lemma choice_location (h : LineInput.{v}) (hr : 0 ≤ r) (hD : 0 < D) (hl : 0 < l)
    (hM : 1 ≤ M) (ht : X.Tails c C u r l D ξ)
    (hz : ∀ᵐ ω ∂X.law, ∃ x : ℤ, X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω) ∧
      |(Z ω:ℝ)-x| ≤ M*(D/l)) (t : ℝ) (ht' : 1 ≤ t) :
    X.law.real {ω | t*((M+4)*(D/l)) < |(Z ω:ℝ)-ξ*r|} ≤ 2*C*Real.exp (-c*t) := by
  have hm := le_mul_of_one_le_left
    (mul_nonneg (zero_le_one.trans hM) (div_pos hD hl).le) ht'
  refine le_trans ?_ (winner_tail h ht hl hr hD ht' 0)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hz] with ω hω hfar
  obtain ⟨x,hx,he⟩ := hω
  refine ⟨x,hx,?_⟩
  rw [Int.cast_zero,sub_zero]
  change t*((M+4)*(D/l)) < |(Z ω:ℝ)-ξ*r| at hfar
  linarith only [hm,he,hfar,abs_sub_le (Z ω:ℝ) (x:ℝ) (ξ*r)]

lemma choice_reward (h : LineInput.{v}) (hr : 0 ≤ r) (hD : 0 < D)
    (hM : 1 ≤ M) (ht : X.Tails c C u r l D ξ)
    (hz : ∀ᵐ ω ∂X.law, ∃ q, X.HasScore 0 r u (Z ω) 0 ω q ∧ X.score 0 r u 0 ω - M*D ≤ q)
    (ht' : 1 ≤ t) :
    X.law.real {ω | ∃ q, X.HasScore 0 r u (Z ω) 0 ω q ∧
      t*choiceScale c C M*D < r*X.speed u - q} ≤ C*Real.exp (-c*t) := by
  have hs := mul_le_mul_of_nonneg_right (choiceScale_reward c C hM ht') hD.le
  refine le_trans ?_ (winner_shortfall h ht hr ht' 0)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hz] with ω hω hbad
  obtain ⟨p,hp,he⟩ := hω
  obtain ⟨q,hq,hq'⟩ := hbad
  rw [hp.unique hq] at he
  linarith only [he,hq',hs]

end TetrominoDeposition.Ages.Diagram
