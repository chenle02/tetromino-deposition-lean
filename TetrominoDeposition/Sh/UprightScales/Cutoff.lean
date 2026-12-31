/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. The maximum affordable slope, Chapter 20.
Adapted from Ages/Cutoff and CutoffOrder for the one-sided anchor speed increment. Adapted
from Sh/Scales/Cutoff.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ} {T t : Time}

variable {r p D E : ℝ}

def cutoff (g : ℝ → ℝ) (cap r D : ℝ) : ℝ :=
  sSup {b : ℝ | b ∈ Icc 0 cap ∧ r * (g b - g 0) ≤ D}

lemma greatest (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : 0 < cap) (r : ℝ) (hd : 0 < D) :
    IsGreatest {b : ℝ | b ∈ Icc 0 cap ∧ r * (g b - g 0) ≤ D} (cutoff g cap r D) := by
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun u v => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hl u v
  have hκ : Continuous (fun b => r * (g b - g 0)) :=
    continuous_const.mul (hg.continuous.sub continuous_const)
  have hcompact : IsCompact {b : ℝ | b ∈ Icc 0 cap ∧ r * (g b - g 0) ≤ D} :=
    isCompact_Icc.inter_right (isClosed_le hκ continuous_const)
  exact hcompact.isGreatest_sSup ⟨0, ⟨le_rfl, hc.le⟩, by simpa using hd.le⟩

lemma cutoff_lower (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : 0 < cap)
    (hr : 0 < r) (hd : 0 < D) : min cap (D/r) ≤ cutoff g cap r D := by
  have h₀ := (lt_min hc (div_pos hd hr)).le
  refine (greatest hl hc r hd).2 ⟨⟨h₀, min_le_left _ _⟩, (le_div_iff₀' hr).mp ?_⟩
  have h₁ := (abs_le.mp (hl (min cap (D/r)) 0)).2
  rw [sub_zero, abs_of_nonneg h₀] at h₁
  exact h₁.trans (min_le_right _ _)

lemma cutoff_tight (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : 0 < cap)
    (hr : 0 < r) (hd : 0 < D) (hin : cutoff g cap r D < cap) :
    r * (g (cutoff g cap r D) - g 0) = D := by
  let x := cutoff g cap r D
  have hg := greatest hl hc r hd
  refine le_antisymm hg.1.2 (le_of_not_gt fun hlt => ?_)
  let y := min cap (x + (D/r - (g x - g 0)))
  have hy : x < y := lt_min hin (lt_add_of_pos_right _ (sub_pos.mpr ((lt_div_iff₀' hr).mpr hlt)))
  have hstep := (abs_le.mp (hl y x)).2
  rw [abs_of_nonneg (sub_nonneg.mpr hy.le)] at hstep
  have hu : y ≤ x + (D/r - (g x - g 0)) := min_le_right _ _
  exact hy.not_ge (hg.2 ⟨⟨hg.1.1.1.trans hy.le, min_le_left _ _⟩,
    (le_div_iff₀' hr).mp (by linarith only [hu, hstep])⟩)

lemma cutoff_order (hv : ConvexOn ℝ univ g) (hl : ∀ u v, |g u - g v| ≤ |u-v|)
    (hc : 0 < cap) (hr : 0 < r) (hp : 0 < p) (hd : 0 < D) (he : 0 < E)
    (hle : D/r ≤ E/p) :
    cutoff g cap r D ≤ cutoff g cap p E ∧
    (D/r)/(E/p) * cutoff g cap p E ≤ cutoff g cap r D := by
  have hg := greatest hl hc r hd
  have hk := greatest hl hc p he
  have hq := div_pos he hp
  let a := (D/r)/(E/p)
  let x := cutoff g cap p E
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨(div_pos (div_pos hd hr) hq).le, (div_le_one hq).mpr hle⟩
  have hm := hv.2 (mem_univ x) (mem_univ 0) ha.1 (sub_nonneg.mpr ha.2)
    (show a + (1-a) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hm
  have hscale : g (a*x) - g 0 ≤ a * (g x - g 0) := by linarith only [hm]
  constructor
  · exact hk.2 ⟨hg.1.1, (le_div_iff₀' hp).mp (((le_div_iff₀' hr).mpr hg.1.2).trans hle)⟩
  have hx := hk.1.1.1
  refine hg.2 ⟨⟨mul_nonneg ha.1 hx, (mul_le_of_le_one_left hx ha.2).trans hk.1.1.2⟩, ?_⟩
  refine (le_div_iff₀' hr).mp (hscale.trans ?_)
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' hp).mpr hk.1.2) ha.1).trans_eq
    (div_mul_cancel₀ _ hq.ne')

end TetrominoDeposition.Sh.UprightScales
