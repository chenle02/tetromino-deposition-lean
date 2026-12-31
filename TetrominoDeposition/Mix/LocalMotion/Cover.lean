/-
Le Chen. Motion test: the bad events of L:mix-a12 cover every failure,
and the choice of the slope. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Inputs
public import TetrominoDeposition.Mix.LocalMotion.Sample
public import TetrominoDeposition.Mix.NoiseExists

@[expose] public section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Time good)
open Cell (exactDepth search_event)
open Ages (Diagram)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- What almost every sample satisfies, for all windows and sites at once. -/
structure Fine (ω : S) : Prop where
  good : good (X.N ω)
  depth : exactDepth (X.N ω)
  finite : ∀ a t : Time, a ≤ t → ∀ x,
    (noiseRoutes X.d (eClocks X ω) (sNoise X ω) a t x).Finite

lemma fine_all : ∀ᵐ ω ∂X.law, Fine X ω := by
  obtain ⟨hl, -⟩ := Bridge.stickyBridge S X
  filter_upwards [search_event X.clocks.1, search_event hl.clocks, hl.cadlag] with ω h hg hc
  obtain ⟨U, -, hU⟩ := noiseConstruction X.d
  exact ⟨h.1, h.2, fun a t hat x => ((hU _ hg.1 _ hc 0).2.2 a t hat x).1⟩

/-- The slope h at the tolerance δ: a fixed power of δ, with K(h) ≤ δ h / 16. -/
theorem slope_choice (hU : UniformSpeedUpper.{v}) : ∃ m p : ℝ, 0 < m ∧ m ≤ 1 ∧ 0 < p ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < m * δ ^ p ∧ m * δ ^ p ≤ 1 ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
        X.speed (m * δ ^ p) - X.speed 0 ≤ δ * (m * δ ^ p) / 16 := by
  obtain ⟨β, C, h, hβ, hC, hh, hh1, H⟩ := hU
  let m := min h ((16 * C)⁻¹ ^ (1 / β))
  have hm : 0 < m := lt_min hh (by positivity)
  refine ⟨m, 1 / β, hm, (min_le_left _ _).trans hh1, by positivity, ?_⟩
  intro δ hδ hδ1
  have hd : 0 < δ ^ (1 / β) := Real.rpow_pos_of_pos hδ _
  have hd1 : δ ^ (1 / β) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hmh : m * δ ^ (1 / β) ≤ h :=
    (mul_le_of_le_one_right hm.le hd1).trans (min_le_left _ _)
  have hu : 0 < m * δ ^ (1 / β) := mul_pos hm hd
  refine ⟨hu, hmh.trans hh1, fun S _ X => (H S X _ hu.le hmh).trans ?_⟩
  have e1 : m ^ β ≤ (16 * C)⁻¹ := by
    calc m ^ β ≤ ((16 * C)⁻¹ ^ (1 / β)) ^ β := Real.rpow_le_rpow hm.le (min_le_right _ _) hβ.le
      _ = (16 * C)⁻¹ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have e2 : (m * δ ^ (1 / β)) ^ β = m ^ β * δ := by
    rw [Real.mul_rpow hm.le hd.le, ← Real.rpow_mul hδ.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  rw [Real.rpow_add hu, Real.rpow_one, e2]
  calc C * (m * δ ^ (1 / β) * (m ^ β * δ))
      ≤ C * (m * δ ^ (1 / β) * ((16 * C)⁻¹ * δ)) := by gcongr
    _ = δ * (m * δ ^ (1 / β)) / 16 := by field_simp

/-- One of the three straight tests, the depth test or the profile test fails. -/
def Fails (h ε : ℝ) (t r : Time) (y : ℤ) (ω : S) : Prop :=
  (∃ u ∈ ({0, h, -h} : Finset ℝ),
    ε * r < |X.score (↑(t - r)) r u y ω - r * X.speed u|) ∨
  (∃ x q, X.HasScore (↑(t - r)) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y|) ∨
  ∃ z : ℤ, |(z : ℝ) - y| ≤ 24 * r ∧
    ε * r < |X.score 0 (↑(t - r)) 0 z ω - X.score 0 (↑(t - r)) 0 y ω|

theorem steady_or_fails {δ h : ℝ} {t r : Time} (hrt : r ≤ t) (y : ℤ) {ω : S} (hω : Fine X ω)
    (hδ : 0 < δ) (hh : 0 < h) (hh1 : h ≤ 1) (hK : X.speed h - X.speed 0 ≤ δ * h / 16)
    (hs : X.speed (-h) = X.speed h) (hf : ¬ Fails X h (δ * h / 100) t r y ω) :
    Steady X δ t r y ω := by
  unfold Fails at hf
  push Not at hf
  obtain ⟨h1, h2, h3⟩ := hf
  have a0 := abs_le.mp (h1 0 (by simp))
  have ap := abs_le.mp (h1 h (by simp))
  have am := abs_le.mp (h1 (-h) (by simp))
  rw [hs] at am
  refine steady_of X hrt (κ := X.speed h - X.speed 0) (h := h) (C₀ := 24) hω.good hω.depth
    (hω.finite _ _ tsub_le_self y) hδ hh hh1 hK rfl ?_ ?_ ?_ h2 h3
  · linarith [mul_comm (r : ℝ) (X.speed 0)]
  · have e : (r : ℝ) * (X.speed 0 + (X.speed h - X.speed 0) + δ * h / 100) =
      r * X.speed h + δ * h / 100 * r := by ring
    linarith
  · have e : (r : ℝ) * (X.speed 0 + (X.speed h - X.speed 0) + δ * h / 100) =
      r * X.speed h + δ * h / 100 * r := by ring
    linarith

end TetrominoDeposition.Mix.LocalMotion
