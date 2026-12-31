/-
Le Chen. One side of the slope comparison at zero tilt, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Envelope
public import TetrominoDeposition.Ages.Cutoff
public import TetrominoDeposition.Ages.PhysicalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {X : Diagram Ω}
  {a γ K θ cap r T A b : ℝ} {v B : ℝ → ℝ}

lemma reference (hs : X.SpeedInput a γ K) (sc : PhysicalScaleProps v B)
    (vel : velocity X.law X.N (marks ∘ X.B) = v) (hr : 0 < r) :
    (X.α : ℝ) * r * X.curvature 0 (X.d / B r) = X.d * B r := by
  have hk : r * X.physicalGap (1 / B r) = B r := by
    simpa only [Diagram.physicalGap, vel, Shells.Variables.kappa] using sc.2.2.2.2.1 r hr
  have he : X.curvature 0 (X.d / B r) =
      X.speed (X.d * (1 / B r)) - X.speed 0 := by
    rw [Diagram.curvature, zero_add, zero_sub, hs.2.2.1, ← mul_div_assoc, mul_one]
    ring
  calc
    _ = X.d * (r * X.physicalGap (1 / B r)) := by
      rw [he, X.physicalGap_scale, ← StationaryPhysicalProof.d_mul_d X]
      ring
    _ = X.d * B r := by rw [hk]

/-- Feasibility supplies the upper comparison even if the cutoff binds. -/
lemma slope_le (hs : X.SpeedInput a γ K) (hc : 0 < cap) (ht : 0 < T)
    (hb : 0 < b) (hA : 0 < A) (hp : 0 < X.envelope 0 θ T)
    (henv : X.envelope 0 θ T ≤ A * b)
    (href : T * X.curvature 0 (X.d / b) = X.d * b) :
    X.slope 0 θ cap T ≤ (X.d + A) / b := by
  let h := X.slope 0 θ cap T
  have hd := X.d_pos
  have hfeas : T * X.curvature 0 h ≤ A * b :=
    (Diagram.cutoff_greatest hs hc ht hp 0).1.2.trans henv
  rcases le_or_gt h (X.d / b) with hh | hh
  · exact hh.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hA.le) hb.le)
  have hpos := (div_pos hd hb).trans hh
  let q := X.d / b / h
  have hq : q ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos (div_pos hd hb) hpos).le, (div_le_one hpos).mpr hh.le⟩
  have hcurv := Diagram.curvature_scale hs hq 0 h
  have hqh : q*h = X.d / b := div_mul_cancel₀ _ hpos.ne'
  rw [hqh] at hcurv
  have hmain : X.d * b ≤ X.d * (A / h) := by
    calc
      _ = T * X.curvature 0 (X.d / b) := href.symm
      _ ≤ T * (q * X.curvature 0 h) := mul_le_mul_of_nonneg_left hcurv ht.le
      _ = q * (T * X.curvature 0 h) := mul_left_comm _ _ _
      _ ≤ q * (A * b) := mul_le_mul_of_nonneg_left hfeas hq.1
      _ = X.d * (A / h) := by dsimp [q]; field_simp
  have ha : b * h ≤ A := (le_div_iff₀ hpos).mp (le_of_mul_le_mul_left hmain hd)
  apply (le_div_iff₀ hb).mpr
  change h * b ≤ X.d + A
  rw [mul_comm]
  exact ha.trans (le_add_of_nonneg_left hd.le)

end TetrominoDeposition.Cell.Recent
