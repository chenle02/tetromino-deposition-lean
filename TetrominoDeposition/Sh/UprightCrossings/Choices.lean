/-
Le Chen. T:sh-order, I13e–g. D3. The finite menu precedes the lines, systems and draws.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Choices.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Collection
public import TetrominoDeposition.Shells.Diameter.GridCover

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {e H : ℝ} {k : ℕ} {z : Fin k → Datum}

def choices (p : Panels) := (Finset.univ : Finset p.Idx).powerset.filter p.Compatible

lemma mem_choices {F : Finset p.Idx} : F ∈ p.choices ↔ p.Compatible F := by
  simp [choices]

lemma choices_nonempty (p : Panels) : p.choices.Nonempty :=
  ⟨∅,mem_choices.mpr ⟨by simp,fun _ => by simp [panelBoxes]⟩⟩

def listBound (d D : ℝ) (K : ℕ) : ℕ :=
  2^(K*((Diameter.grid (D*K/d+2)).card*2))

lemma Fit.grid_sub (f : p.Fit c C δ) :
    p.grid ⊆ Diameter.grid (p.D*p.K/p.d+2) := by
  have hk : 0 < (p.K:ℝ) := Nat.cast_pos.mpr f.hK
  have hd := f.hd
  have hD : 0 < p.D := by linarith [f.hD]
  have h₁ : p.S.W p.r*p.d ≤ p.w*p.K := by
    have h := f.move
    rw [← mul_div_assoc,div_le_iff₀ hk] at h
    exact h
  have h₂ : p.D*p.S.W p.r ≤ p.D*p.K/p.d*p.w := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left h₁ hD.le]
  have hs : p.w ≤ p.spacing := Int.le_ceil _
  intro i hi
  apply Diameter.grid_mem.mpr
  have hx : |(i:ℝ)| ≤ (p.D*p.S.W p.r+2*p.w)/p.spacing := Diameter.grid_mem.mp hi
  apply hx.trans
  rw [div_le_iff₀ f.space.1]
  linarith only [h₂,mul_le_mul_of_nonneg_left hs (show 0 ≤ p.D*p.K/p.d+2 by positivity)]

lemma Fit.choices_bound (f : p.Fit c C δ) : p.choices.card ≤ listBound p.d p.D p.K := by
  unfold choices listBound
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_powerset,Finset.card_univ]
  have he : Fintype.card p.Idx = p.K*(p.grid.card*2) := by simp [Idx]
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Finset.card_le_card f.grid_sub)))

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
