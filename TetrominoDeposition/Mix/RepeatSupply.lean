/-
Le Chen. L:mix-repeat, closed. The event that two sets are joined at a bounded cost is
null-measurable for one copy: the film reads it by a measurable test (`GainPeak.joined_read`),
and almost every section of that test in the unused half is the event. With the power
inequality this gives `RepeatSupply`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatTarget
import TetrominoDeposition.Mix.RepeatPower
import TetrominoDeposition.Shells.GainPeak
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

universe v

namespace Repeated

open Ages (Diagram)

/-- The event of one copy is an event of its clocks, up to a null set. -/
theorem joined_null {S : Type*} [MeasurableSpace S] (X : Diagram S) {e s : ℝ} (he : 0 ≤ e)
    (hs : 0 < s) (K : ℝ) (U W J : Set ℤ) :
    NullMeasurableSet (joinedIn X e (e + s) U W J K) X.law := by
  have := X.prob
  obtain ⟨E, hE, hread⟩ := Shells.GainPeak.joined_read (launchSpeed X)
    (-(X.physical (e + s) : ℝ)) (s / X.α) (K / X.d) U W J
  have h : ∀ᵐ w ∂X.law.prod X.law, copies X w ∈ E ↔ w.2 ∈ joinedIn X e (e + s) U W J K := by
    filter_upwards [joined_film X he hs.le K U W J,
      copies_regular X (a := 0) (div_pos hs X.pos) ∅] with w h₁ h₂
    exact (hread _ h₂.1).trans h₁
  obtain ⟨ω', hω'⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have hm : MeasurableSet {ω | copies X (ω', ω) ∈ E} :=
    ((copies_meas X).comp measurable_prodMk_left) hE
  exact hm.nullMeasurableSet.congr hω'

end Repeated

/-- **L:mix-repeat.** The supply of C7. -/
theorem repeatSupply : RepeatSupply.{v} := by
  intro hs hr hc k hk
  obtain ⟨C, hC, h⟩ := Repeated.uniformPower hs hr hc k hk
  refine ⟨C, hC, fun η D D' ε h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨s₁, hs₁, h⟩ := h η D D' ε h₁ h₂ h₃ h₄
  refine ⟨s₁, hs₁, fun S _ X s A hsA hA e z U W J he a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => ?_⟩
  have s0 : 0 < s := by linarith
  exact ⟨Repeated.joined_null X he s0 _ U W univ, Repeated.joined_null X he s0 _ U W J,
    h S X s A hsA hA e z U W J he a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈⟩

end TetrominoDeposition.Mix
