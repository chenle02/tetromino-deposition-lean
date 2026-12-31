/-
Le Chen. The scales of a diagram as a scale structure of the dual, with
constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Shells.Dual.Estimates
public import TetrominoDeposition.Cell.PhysicalScaleBounds
public import TetrominoDeposition.Speed.StrictClauses
public import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.PathCost

open Ages (Diagram)
open Shells.Dual (Standing)
open Shells.Variables (Scales kappa)
open Cell.PhysicalScale (invScale)

universe v

variable {S : Type v} [MeasurableSpace S]

/-- The scales of X, with the constants of E:mix-43. -/
def ages (X : Diagram S) (t₀ a b R : ℝ) : Scales where
  B := invScale X.speed
  t₀ := t₀
  a := a
  b := b
  R := R

lemma gain_pos (X : Diagram S) : Cell.StrictSpeedGain X.speed :=
  fun _ hx => sub_pos.2 (Speed.speed_gain X hx)

/-- The scale of an age is the inverse scale of the speed. -/
lemma scale_eq {X : Diagram S} {s A : ℝ} (hs : 0 < s) (h : IsScale X s A) :
    invScale X.speed s = A := by
  have hA : 0 < A := one_pos.trans_le h.1
  have h2 : s * kappa X.speed (1 / A) = A := h.2
  have hk : kappa X.speed (1 / A) = A / s := by
    rw [eq_div_iff hs.ne', mul_comm]
    exact h2
  have hz : 1 / A * kappa X.speed (1 / A) = 1 / s := by
    rw [hk]
    field_simp
  rw [Cell.PhysicalScale.invScale_eq_inv_of_pos hs,
    Cell.PhysicalScale.invArg_eq_of_spec (Speed.speed_convex X) (gain_pos X)
      (one_div_pos.2 hA) hz, one_div, inv_inv]

/-- One choice of constants makes the scales of every diagram a scale structure of the dual. -/
theorem standing (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) :
    ∃ t₀ a b R : ℝ, 1 ≤ t₀ ∧ 0 < a ∧ a < b ∧ b < 1/2 ∧ 1 ≤ R ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), Standing (ages X t₀ a b R) X.speed := by
  obtain ⟨_, _, s₀, _, _, hs₀, hS⟩ := HS
  obtain ⟨a, b, R, t₀, ha, hab, hb, hR, ht₀, hP⟩ := HP
  refine ⟨max s₀ t₀, a, b, R, hs₀.trans (le_max_left _ _), ha, hab, hb, hR, fun S _ X => ?_⟩
  have hc : Continuous (kappa X.speed) := (Speed.speed_cont X).sub continuous_const
  obtain ⟨h1, h2, h3, _, h5, _⟩ :=
    Cell.PhysicalScale.invScale_props (Speed.speed_convex X) hc (gain_pos X)
  have key : ∀ s, max s₀ t₀ ≤ s → IsScale X s (invScale X.speed s) := fun s hs => by
    have hs0 : s₀ ≤ s := (le_max_left _ _).trans hs
    obtain ⟨A, hA, _⟩ := (hS S X s hs0).1
    rwa [scale_eq (one_pos.trans_le (hs₀.trans hs0)) hA]
  exact ⟨⟨hs₀.trans (le_max_left _ _), ha, hab, hb, hR, h1, h5, h3, h2, fun s t hs hst =>
    hP S X s t _ _ ((le_max_right _ _).trans hs) hst (key s hs) (key t (hs.trans hst))⟩,
    Speed.speed_even X, Speed.speed_convex X⟩

end TetrominoDeposition.Mix.PathCost
