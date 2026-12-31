/-
Le Chen. A deterministic test at the observed panel starts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PanelFaces
public import TetrominoDeposition.Shells.Selected.Loss
public import TetrominoDeposition.Shells.Diameter.Association
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Diameter (site_finite mesh_faces)

variable {n : ℕ} {r a w : ℝ}

def panelTest (a r w d : ℝ) (b : Fin n → ℤ) : Test :=
  ⟨n,front a r,fun i => siteWindow (b i) w,d⟩

lemma panel_window (z w : ℝ) : OrdConnected (siteWindow z w) := by
  refine ⟨?_⟩
  intro x hx y hy j hj
  change |(j:ℝ)-z| ≤ w
  change |(x:ℝ)-z| ≤ w at hx
  change |(y:ℝ)-z| ≤ w at hy
  rw [abs_le] at hx hy ⊢
  have h₁ : (x:ℝ) ≤ j := Int.cast_le.mpr hj.1
  have h₂ : (j:ℝ) ≤ y := Int.cast_le.mpr hj.2
  constructor <;> linarith only [hx.1,hy.2,h₁,h₂]

lemma panel_short (z : ℤ) (hw : 0 ≤ w) : Short (siteWindow z w) (2*w) := by
  refine ⟨⟨z,by simpa [siteWindow] using hw⟩,site_finite _ _,panel_window _ _,?_⟩
  intro i hi j hj
  rw [two_mul]
  refine (abs_sub_le (i:ℝ) z j).trans (add_le_add hi ?_)
  rw [abs_sub_comm]
  exact hj

lemma panel_fits (hr : 0 < r) (a w d : ℝ) (b : Fin n → ℤ) :
    (panelTest a r w d b).fits a (n*r) := by
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := mesh_faces a hr rfl i.isLt
  exact ⟨.inl rfl,⟨h₁,h₂.trans h₃⟩,panel_window _ _⟩

end TetrominoDeposition.Shells.Selected
