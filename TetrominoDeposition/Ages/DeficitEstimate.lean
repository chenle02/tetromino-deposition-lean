/-
Le Chen. Absolute score deviation from a bound on the expected shortfall. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.HorizonRatio
public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.TailMomentShortfall
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u p D a γ M c C : ℝ}

lemma centred_moment (hi : Integrable (X.score 0 p u 0) X.law)
    (hm : X.mean p u ≤ p*X.speed u)
    (hd : Integrable (X.shortfall u p) X.law) :
    (∫ ω, |X.score 0 p u 0 ω - p*X.speed u| ∂X.law) ≤
      2 * ∫ ω, X.shortfall u p ω ∂X.law := by
  have h' : Integrable (fun ω => X.score 0 p u 0 ω - p*X.speed u) X.law :=
    hi.sub (integrable_const _)
  have he : (∫ ω, X.score 0 p u 0 ω - p*X.speed u ∂X.law) ≤ 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_nonpos.mpr hm
  have hb : (∫ ω, |X.score 0 p u 0 ω - p*X.speed u| ∂X.law) ≤
      ∫ ω, X.score 0 p u 0 ω - p*X.speed u + 2*X.shortfall u p ω ∂X.law := by
    refine integral_mono h'.abs (h'.add (hd.const_mul 2)) ?_
    intro ω
    change |X.score 0 p u 0 ω - p*X.speed u| ≤ _ + 2 * X.shortfall u p ω
    rw [abs_le]
    unfold shortfall
    constructor <;> linarith only [le_max_left (p*X.speed u - X.score 0 p u 0 ω) 0,
      le_max_right (p*X.speed u - X.score 0 p u 0 ω) 0]
  rw [integral_add h' (hd.const_mul 2),integral_const_mul] at hb
  exact hb.trans (add_le_of_nonpos_left he)

lemma short_time_moment (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hc : 0 < c) (hC : 0 < C) (hu : |u| ≤ a)
    (hp : p ∈ Icc 0 1) :
    (∫ ω, |X.score 0 p u 0 ω - p*X.speed u| ∂X.law) ≤
      4*shortfallConstant a c C M := by
  obtain ⟨hi,hm,_⟩ := (hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 p hp.1
  obtain ⟨hd,hb⟩ := shortfall_moment hk hs hv hc hC hu hp.1
  have hM := shortfallConstant_pos ((abs_nonneg u).trans hu) hC c M
  refine (centred_moment hi hm hd).trans ?_
  linarith only [hb,mul_le_mul_of_nonneg_left hp.2 hM.le]

end Diagram

end TetrominoDeposition.Ages
