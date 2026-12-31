/- Le Chen. I4b, following SQ1 Q5d (b). Linear approximation for the pinned law. Adapted
from Ages/GapMeshRound. Adapted from Sh/Decay/Runs/Round.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Jensen

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

open Graphical Ages.Diagram

lemma mesh_round {ν : Measure (Profile ℝ)}
    {C b W δ ρ L ε : ℝ} {n : ℕ} {i j : ℤ}
    (hν : Pinned ν) (hC : 0 < C) (hb : 0 < b) (hW : 0 < W)
    (he : 0 < ε) (hd : δ ≤ ρ) (hρ : (6*C+2)*ρ = (ε/2)^2)
    (hj : |(i:ℝ)-j| ≤ L) (hL : L ≤ ρ*W)
    (hm : ∀ k : ℤ, (∫ P, |P k| ∂ν) ≤ C*b*(δ*W+|(k:ℝ)|))
    (hg : gapEnergy ν b n ≤ 4*C+2) :
    ν.real {P | ε/2*(W*b) ≤ |P i-P j| + |gapSlope b n P| * (L*b)} ≤ ε/2 := by
  have := hν.prob
  have hL₀ := (abs_nonneg _).trans hj
  have hi : Integrable (fun P => |P i-P j|) ν := ((hν.int i).sub (hν.int j)).abs
  have hs : Integrable (fun P => |gapSlope b n P|) ν := (gap_slope_integrable hν b n).abs
  have hj' : Integrable (fun P : Profile ℝ => |P (i-j)|) ν := (hν.int (i-j)).abs
  have hh : (∫ P, |P i-P j| ∂ν) = ∫ P, |P (i-j)| ∂ν := by
    simpa only [Function.comp_def,Ages.repin,shift,sub_add_cancel,zero_add] using
      (hν.repin j).integral_comp hj'.aestronglyMeasurable
  have ht : Integrable (fun P => |P i-P j| + |gapSlope b n P| * (L*b)) ν :=
    hi.add (hs.mul_const (L*b))
  have hr : 0 < ε/2*(W*b) := by positivity
  refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => add_nonneg (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hL₀ hb.le))) ht _).trans ?_) hr
  rw [integral_add hi (hs.mul_const _),integral_mul_const,hh]
  have h₂ := (gap_energy_lower hν b n).trans hg
  have h₁ := hm (i-j)
  rw [Int.cast_sub] at h₁
  refine (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hd hW.le) (hj.trans hL)) (by positivity)))
    (mul_le_mul h₂ (mul_le_mul_of_nonneg_right hL hb.le) (by positivity)
      (by positivity))).trans_eq ?_
  calc
    _ = (6*C+2)*ρ*(W*b) := by ring
    _ = _ := by rw [hρ]; ring

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
