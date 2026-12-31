/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.ClosedRate
public import TetrominoDeposition.Cell.ChordTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

def ramp (A ω B x : ℝ) := A*(1-2*ω/3) + A*ω/(6*(B+1))*x

lemma ramp_bound (hA : 0 < A) (hB : 0 < B) (hω : 0 < ω) (hx : x ≤ B+1) :
    ramp A ω B x ≤ A*(1-ω/2) := by
  unfold ramp
  have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ A*ω/(6*(B+1)) by positivity)
  rw [show A*ω/(6*(B+1))*(B+1) = A*ω/6 by field_simp] at hh
  linarith

lemma rate_crossing (hv : ConvexOn ℝ univ v) (hmin : ∀ u, v 0 ≤ v u)
    (hl : ∀ u, A*|u| ≤ v u) (hA : 0 < A) (hz : 0 < z) (hω : 0 < ω) (hw : ω < 1)
    (ht : v z-v 0 ≤ A*(1-ω)*z) (hzB : z < B) (hB : 2*v 0 < A*ω*B) :
    ∃ a ∈ Ioo (ω*z/4) B, leftRate v a ≤ A*(1-ω/2) ∧
      ∀ h ∈ Ioc (0:ℝ) 1, leftRate v a + A*ω/(6*(B+1))*h^2 ≤ leftRate v (a+h) := by
  have hp := hz.trans hzB
  have hi : leftRate v (ω*z/3) ≤ ramp A ω B (ω*z/3) :=
    (initial_test hv hmin hA hz hω hw ht).trans (le_add_of_nonneg_right (by positivity))
  have he (x : ℝ) (hx : x ∈ Icc B (B+1)) : ramp A ω B x < leftRate v x :=
    (ramp_bound hA hp hω hx.2).trans_lt (final_test hv hl hA hp hω hB hx.1)
  obtain ⟨a,⟨ha,hb⟩,hc,hs⟩ := last_below hv (f:=ramp A ω B)
    (by unfold ramp; fun_prop) (by nlinarith) hi he
  refine ⟨a,⟨by nlinarith,hb⟩,hc.trans (ramp_bound hA hp hω (by linarith)),?_⟩
  rintro h ⟨hh,h1⟩
  refine le_trans ?_ (hs h ⟨hh,h1⟩).le
  unfold ramp at *
  linarith [mul_le_mul_of_nonneg_left (show h^2 ≤ h by nlinarith)
    (show 0 ≤ A*ω/(6*(B+1)) by positivity)]

end Chord

end TetrominoDeposition.Cell
