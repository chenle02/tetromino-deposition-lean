/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Attainment,
displacement and error estimates for the two bins.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofWindowEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

/-- The window of allowed displacements, enlarged at both ends by one bin. -/
lemma between_bins {D K W z w : ℝ} {i j : ℤ} (hK : 1 ≤ K) (hW : 0 ≤ W)
    (hz : |z-w| ≤ D*K*W) (hi : |(i:ℝ)-z| ≤ W) (hj : |(j:ℝ)-w| ≤ W) :
    |(i:ℝ)-z| ≤ 1*K*W ∧ |(j:ℝ)-i| ≤ (D+2)*(K*W) := by
  have h := mul_le_mul_of_nonneg_right hK hW
  refine ⟨by linarith only [hi,h],abs_le.mpr ?_⟩
  rcases abs_le.mp hi with ⟨h₁,h₂⟩
  rcases abs_le.mp hj with ⟨h₃,h₄⟩
  rcases abs_le.mp hz with ⟨h₅,h₆⟩
  constructor <;> linarith

/-- The lower estimate covers all histories. Use I10a to attain the least cost.
A witness for the upper estimate rules out the infinite case. -/
lemma least_in_band (paths : UprightPaths.{u}) {n : Counts} (hg : good n)
    {a b : Layer} (hs : Anchor.Span a b) {i j : ℤ} {v y δ : ℝ}
    (hl : ∀ p, Endpoints (Anchor.axis n) none a b i j p → y-δ ≤ cost v p)
    (hu : Slab.Reach (Anchor.axis n) v a b i j (y+δ)) :
    ∃ V : ℝ, least v n a b j i = ↑V ∧ |V-y| ≤ δ := by
  obtain ⟨q,hq,hi,hj,hc⟩ := hu
  rcases (paths.maxima n hg a b hs).1 j i v with h | ⟨p,hp,hi',hj',_,he,hm⟩
  · exact (h.2.2 ⟨q,hq,hi,hj⟩).elim
  have hlow := hl p ⟨hp,hi',hj'⟩
  have hup : cost v p ≤ cost v q := by
    have h := hm q hq hi hj
    change p.Across (Anchor.axis n) none a b at hp
    rw [cost,cost,History.duration,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
    exact sub_le_sub_left h _
  exact ⟨cost v p,he,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Combine ordinary exponential and stretched exponential errors, with no change
in the thresholds other than requiring K ≥ 1. -/
lemma two_errors {C H c h K ν : ℝ} (hC : 0 < C) (hH : 0 < H)
    (hc : 0 < c) (hh : 0 < h) (hK : 1 ≤ K) :
    C*Real.exp (-(c*K))+H*Real.exp (-(h*K^ν)) ≤
      (C+H)*Real.exp (-(min c h*K^(min 1 ν))) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hK (min_le_left 1 ν)
  rw [Real.rpow_one] at h₁
  have h₂ := Real.rpow_le_rpow_of_exponent_le hK (min_le_right 1 ν)
  have h₃ : 0 ≤ K^(min 1 ν) := by positivity
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul (min_le_left _ _) h₁ h₃ hc.le))) hC.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul (min_le_right _ _) h₂ h₃ hh.le))) hH.le)

end TetrominoDeposition.Sh.Upright.TiltedPanel
