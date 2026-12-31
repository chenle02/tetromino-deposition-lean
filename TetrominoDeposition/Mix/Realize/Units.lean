/-
Le Chen. The units of one radius at a fraction. The parts of X11 that
read a scale only through its width W are used at the physical radius r/α with the width
A(r)². Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutMatchTarget
public import TetrominoDeposition.Mix.ShellTarget
public import TetrominoDeposition.Exchange.MatchTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Cell (Copies Horizon Tag)
open Exchange.Match (hole windows Adds)
open Shells.Variables (Scales radius)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The scale object whose width at the physical time s is A(α s)². Its B is a unit of length here
and not of cost: the cost unit A/d is not used by the parts of X11 that are applied to it. The
other fields are not used. -/
def ageScales (A : ℝ → ℝ) : Scales := ⟨fun s => A (X.α * s), 1, 0, 0, 1⟩

/-- The physical radius of the level j. -/
def ageRadius (j : ℕ) : ℝ := radius j / X.α

variable {X}

lemma ageRadius_pos (j : ℕ) : 0 < ageRadius X j :=
  div_pos (by unfold radius; positivity) X.pos

lemma age_radius (j : ℕ) : X.α * ageRadius X j = radius j :=
  mul_div_cancel₀ _ X.pos.ne'

lemma ageScales_W (A : ℝ → ℝ) (r : ℝ) : (ageScales X A).W (r / X.α) = A r ^ 2 := by
  change A (X.α * (r / X.α)) ^ 2 = _
  rw [mul_div_cancel₀ _ X.pos.ne']

/-- The hole of X10 at the physical radius is the hole of D10. -/
theorem hole_units (A : ℝ → ℝ) (r D h : ℝ) :
    hole (ageScales X A) (r / X.α) D h = cutHole (cutUnits X r (A r)) D h := by
  funext p
  unfold hole cutHole cutUnits
  rw [ageScales_W]

theorem windows_units (A : ℝ → ℝ) (r D h w : ℝ) :
    windows (ageScales X A) (r / X.α) D h w = cutWindows (cutUnits X r (A r)) D h w := by
  simp only [windows, cutWindows, cutUnits, ageScales_W]

theorem adds_units {A : ℝ → ℝ} {r D : ℝ} {V : Type} [MeasurableSpace V]
    {pts : Clock × Clock → V → Bool → Set (ℝ × Tag)} {c : Clock × Clock → V → Clock × Clock}
    (H : CutAdds (cutUnits X r (A r)) D pts c) : Adds (ageScales X A) (r / X.α) D pts c where
  meas := H.meas
  reads := H.reads
  inside := by
    rw [ageScales_W]
    exact H.inside
  adds := H.adds

/-- The hole at h = 1 is the cylinder of the shell tests, from the first age on. -/
theorem hole_age {A : ℝ → ℝ} {t₀ D : ℝ} {j : ℕ} (h : t₀ ≤ radius j) :
    hole (ageScales X A) (ageRadius X j) D 1 = ageCylinder X A t₀ D j := by
  rw [ageRadius, hole_units]
  funext p
  simp only [cutHole, cutUnits, ageCylinder, max_eq_left h, one_mul]
  rfl

end OneDiagram

end TetrominoDeposition.Mix.Realize
