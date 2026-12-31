/-
Le Chen. A uniform lower bound on the speed for the search estimate. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteeringNoiseFlat
public import TetrominoDeposition.Ages.PhysicalScale
public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C M H γ : ℝ}

lemma noise_floor (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hn : X.NoiseInput H) (ha : 0 < a) (hH : 0 < H)
    (hC : 0 < C) (u : ℝ) :
    -((48*H+1+4*C*Real.sqrt H)/H) ≤ X.speed u := by
  have hu : |(0:ℝ)| ≤ a+1 := by rw [abs_zero]; positivity
  obtain ⟨hi,hm,hf⟩ := (hs.1 0 hu).1 H hH.le
  let E := {ω | 4*C*Real.sqrt H ≤ |X.score 0 H 0 0 ω - X.mean H 0|}
  have he : X.law.real E ≤ 1/4 := by
    have hi' : Integrable (fun ω => |X.score 0 H 0 0 ω - X.mean H 0|) X.law :=
      (hi.sub (integrable_const _)).abs
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*C*Real.sqrt H)
    refine (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hi' _).trans (hf.trans_eq ?_)
    ring
  let A := {ω | ¬ ∃ q, X.HasScore 0 H 0 0 0 ω q ∧ -(48*H+1) ≤ q}
  have hA : X.law.real A ≤ 5/48 := by
    simpa only [mul_one] using steering_noise_flat hn hH le_rfl
      (show |((0:ℤ):ℝ)| ≤ 1 by norm_num)
  refine le_trans ?_ (speed_minimum hv u)
  rw [← neg_div,div_le_iff₀ hH]
  by_contra! hbad
  have he' : (univ : Set Ω) ≤ᵐ[X.law] E ∪ A := by
    filter_upwards [hk.1] with ω hω _
    refine or_iff_not_imp_right.mpr fun h' => ?_
    obtain ⟨q,hq,hq'⟩ := not_not.mp h'
    exact le_trans (by linarith only [hq.le_score hω.1 hω.2,hq',hbad,hm])
      (le_abs_self (X.score 0 H 0 0 ω-X.mean H 0))
  have hp := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he')).trans
    ((measureReal_union_le E A).trans (add_le_add he hA))
  rw [measure_univ,ENNReal.toReal_one] at hp
  norm_num at hp

end Diagram

end TetrominoDeposition.Ages
