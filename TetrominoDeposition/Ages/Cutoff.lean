/-
Le Chen. The feasible slope set has a positive greatest element. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Curvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a γ C cap u r D : ℝ}

lemma speed_continuous (hs : X.SpeedInput a γ C) : Continuous X.speed := by
  have h : LipschitzWith 1 X.speed := LipschitzWith.of_dist_le_mul fun u v => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hs.2.2.2.1 u v
  exact h.continuous

lemma cutoff_greatest (hs : X.SpeedInput a γ C) (hc : 0 < cap) (_hr : 0 < r)
    (hD : 0 < D) (u : ℝ) :
    IsGreatest (X.feasible u cap r D) (X.cutoff u cap r D) := by
  have h : Continuous X.speed := speed_continuous hs
  have hκ : Continuous (fun k => r * X.curvature u k) := by
    unfold curvature
    fun_prop
  have hcompact : IsCompact (X.feasible u cap r D) :=
    isCompact_Icc.inter_right (isClosed_le hκ continuous_const)
  exact hcompact.isGreatest_sSup ⟨0,⟨le_rfl,hc.le⟩,by rw [curvature_zero,mul_zero];exact hD.le⟩

lemma cutoff_lower (hs : X.SpeedInput a γ C) (hc : 0 < cap) (hr : 0 < r)
    (hD : 0 < D) (u : ℝ) :
    min cap (D/r) ≤ X.cutoff u cap r D := by
  have h := (lt_min hc (div_pos hD hr)).le
  refine (cutoff_greatest hs hc hr hD u).2 ⟨⟨h,min_le_left _ _⟩,?_⟩
  exact (le_div_iff₀' hr).mp ((curvature_le hs u h).trans (min_le_right _ _))

lemma cutoff_pos (hs : X.SpeedInput a γ C) (hc : 0 < cap) (hr : 0 < r)
    (hD : 0 < D) (u : ℝ) : 0 < X.cutoff u cap r D :=
  (lt_min hc (div_pos hD hr)).trans_le (cutoff_lower hs hc hr hD u)

lemma cutoff_tight (hs : X.SpeedInput a γ C) (hc : 0 < cap) (hr : 0 < r)
    (hD : 0 < D) (hin : X.cutoff u cap r D < cap) :
    r * X.curvature u (X.cutoff u cap r D) = D := by
  let h := X.cutoff u cap r D
  have hg := cutoff_greatest hs hc hr hD u
  refine le_antisymm hg.1.2 (le_of_not_gt fun hlt => ?_)
  let k := min cap (h + (D/r - X.curvature u h))
  have hk : h < k := lt_min hin (lt_add_of_pos_right _
    (sub_pos.mpr ((lt_div_iff₀' hr).mpr hlt)))
  refine hk.not_ge (hg.2 ⟨⟨hg.1.1.1.trans hk.le,min_le_left _ _⟩,?_⟩)
  have hstep := curvature_step hs u hk.le
  have hu : k ≤ h + (D/r - X.curvature u h) := min_le_right _ _
  exact (le_div_iff₀' hr).mp (by linarith only [hu,hstep])

end Diagram

end TetrominoDeposition.Ages
