/-
Le Chen. A diagram on a space of the lowest universe has a copy in every
universe, so the two inputs of L:mix-a38 may be used on the model space of films.
-/
module

public import TetrominoDeposition.Mix.TiltedTarget
public import TetrominoDeposition.Mix.PathCostTarget
import TetrominoDeposition.Cell.FilmSpeed
public import TetrominoDeposition.Cell.PriorityExtend

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages (Diagram)
open Graphical Cell Cell.Chord

universe v

variable {S : Type} [MeasurableSpace S]

/-- The copy of a diagram in the universe v. -/
def lift (X : Diagram S) : Diagram (ULift.{v} S) where
  α := X.α
  pos := X.pos
  law := X.law.map ULift.up
  prob := (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).2 inferInstance
  N := X.N ∘ ULift.down
  B := X.B ∘ ULift.down
  clocks := pull_marked X.clocks
    ((MeasurableEquiv.ulift : ULift.{v} S ≃ᵐ S).symm.measurePreserving_symm X.law)

lemma lift_real (X : Diagram S) (E : Set (ULift.{v} S)) :
    (lift.{v} X).law.real E = X.law.real (ULift.up ⁻¹' E) := by
  change (X.law.map (MeasurableEquiv.ulift : ULift.{v} S ≃ᵐ S).symm).real E = _
  rw [measureReal_def, MeasurableEquiv.map_apply]
  rfl

lemma lift_speed (X : Diagram S) : (lift.{v} X).speed = X.speed := by
  obtain ⟨ρ, _, hρ, -⟩ := build_model X.clocks
  funext u
  have h : velocity (lift.{v} X).law (lift.{v} X).N (marks ∘ (lift.{v} X).B) =
      velocity X.law X.N (marks ∘ X.B) :=
    (velocity_model (lift.{v} X).clocks hρ).trans (velocity_model X.clocks hρ).symm
  unfold Diagram.speed
  rw [h]
  rfl

lemma lift_scale (X : Diagram S) {r A : ℝ} : IsScale (lift.{v} X) r A ↔ IsScale X r A := by
  unfold IsScale
  rw [lift_speed]

/-- L:mix-grid in the lowest universe. -/
theorem grid_zero (h : UniformGridCost.{v}) : UniformGridCost.{0} := by
  obtain ⟨c, C, E, p, r₀, hc, hC, hE, hp, hr₀, h⟩ := h
  refine ⟨c, C, E, p, r₀, hc, hC, hE, hp, hr₀, fun S _ X m r A hm hr hA => ?_⟩
  obtain ⟨h₁, h₂⟩ := h _ (lift.{v} X) m r A hm hr ((lift_scale X).2 hA)
  rw [lift_speed] at h₁
  refine ⟨h₁, fun e z he => ?_⟩
  have h₃ := h₂ e z he
  rw [lift_real] at h₃
  convert h₃ using 2
  ext ω
  simp only [gridCosts, lift_scale, lift_speed, mem_preimage, mem_compl_iff, mem_ofPred_eq]
  rfl

/-- The bounds of L:mix-a33 at a tilt in the lowest universe. -/
theorem costTilted_zero (h : UniformCostTilted.{v}) : UniformCostTilted.{0} := by
  intro P hP
  obtain ⟨U, V, t₁, hU, hV, ht₁, h⟩ := h P hP
  refine ⟨U, V, t₁, hU, hV, ht₁, fun S _ X r A e u M hr hA he hu hM => ?_⟩
  obtain ⟨h₁, h₂⟩ := h _ (lift.{v} X) r A e u M hr ((lift_scale X).2 hA) he hu hM
  refine ⟨fun D z hD => ?_, fun y => ?_⟩
  · have h₃ := h₁ D z hD
    rw [lift_real] at h₃
    convert h₃ using 2
    ext ω
    simp only [paysTilted, pathCost, lift_speed, mem_preimage, mem_compl_iff, mem_ofPred_eq]
    rfl
  · have h₃ := h₂ y
    rw [lift_real] at h₃
    convert h₃ using 2
    ext ω
    simp only [reachesTilted, pathCost, lift_speed, mem_preimage, mem_compl_iff, mem_ofPred_eq]
    rfl

end TetrominoDeposition.Mix.TiltedVariance
