/-
Le Chen. A positive probability of a gain beyond the cutoff. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LargeChange
public import TetrominoDeposition.Ages.WideRise
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r D l M a γ V η J L A c C : ℝ}

lemma LocalMoments.centre_tail (hm : X.LocalMoments M u r D (D/l))
    (h : LineInput.{v}) (hr : 0 ≤ r) (hD : 0 < D) (hJ : 0 < J) (he : 8*M ≤ J*η) :
    X.law.real {ω | J*D/4 ≤ |X.score 0 r u 0 ω - r*X.speed u|} ≤ η/2 := by
  have hi := ((X.score_integrable h 0 r u 0).sub (integrable_const (r*X.speed u))).abs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < J*D/4)
  refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    hi _).trans ((hm.1 r ⟨hr,le_rfl⟩).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right he hD.le]

lemma large_gain (h : LineInput.{v}) (hv : X.SpeedInput a γ V) (hu : |u| ≤ a)
    (hp : X.PathTest a η A c C) (hm : X.LocalMoments M u r D (D/l))
    (hr : 1 ≤ r) (hl : 0 < l) (hD : 1 ≤ D) (ht : r*X.curvature u l = D)
    (hJ : 1 ≤ J) (hM : M ≤ J) (he : 8*M ≤ J*η)
    (hL : 4 ≤ L) (hj : J ≤ L) (hA : 4*A*J < L) (hs : L*l ≤ 1) :
    η/2 < X.law.real {ω | J*D/2 < X.tiltGain u r (L*l) ω} := by
  have hD' := zero_lt_one.trans_le hD
  have hJ' := zero_lt_one.trans_le hJ
  have hL' := hJ'.trans_le hj
  have hH := one_le_mul_of_one_le_of_one_le hJ hD
  have hw : J*D/(L*l) ≤ D/l := by
    rw [div_le_div_iff₀ (mul_pos hL' hl) hl]
    linarith only [mul_le_mul_of_nonneg_right hj (mul_pos hD' hl).le]
  obtain ⟨hi,hb⟩ := rise_sq_mono h (by positivity : 0 ≤ J*D/(L*l)) hw hm.2.2.2.1
  by_contra! hg
  have htest : X.TestAt η u r (L*l) (J*D) :=
    ⟨fun p hpr => (hm.1 p hpr).trans (mul_le_mul_of_nonneg_right hM hD'.le),hi,
      hb.trans (hm.2.2.2.2.trans
        (pow_le_pow_left₀ hD'.le (le_mul_of_one_le_left hD'.le hJ) 2)),
      X.gain_test hg (hm.centre_tail h (zero_le_one.trans hr) hD' hJ' he)⟩
  exact (large_curvature hv (zero_lt_one.trans_le hr) ht hD' hL hA).not_ge
    (hp u hu r hr _ ⟨mul_pos hL' hl,hs⟩ _ hH htest).1

end Diagram

end TetrominoDeposition.Ages
