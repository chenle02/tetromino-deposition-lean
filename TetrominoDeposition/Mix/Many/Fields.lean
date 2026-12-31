/-
Le Chen. Proof of L:mix-many, sixth part: the old field of one sample and
what holds for it and for its refilled fields almost surely. All statements are over the
samples.
-/
module

public import TetrominoDeposition.Mix.CutSeen
public import TetrominoDeposition.Mix.DiameterTarget
import TetrominoDeposition.Mix.Many.Fail
import TetrominoDeposition.Exchange.OptionsDecent

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ stored)
open Cell.Chord (Film frames flags)
open Exchange
open Shells

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A property of almost every system, for every model by films. -/
def Usual (A : AxisZ → Prop) : Prop :=
  ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks X.α ρ frames flags →
    ∀ᵐ x ∂ρ.prod ρ, A (axis x)

/-- **The old field** ψ is the film with its time moved by N. It has the law of the film. A usual
property holds for it and for its refilled fields, in every box, almost surely. -/
theorem old_field (N : ℝ) : ∃ ψ : S × S → AxisZ,
    MeasurePreserving ψ (X.law.prod X.law) (filmLaw X) ∧
    (∀ᵐ w ∂X.law.prod X.law, SeenFrom (-N) 0 (ψ w) (film X w)) ∧
    ∀ A : AxisZ → Prop, Usual X A → (∀ᵐ w ∂X.law.prod X.law, A (ψ w)) ∧
      ∀ (lo hi : ℝ) (F : Set ℤ), ∀ᵐ w ∂X.law.prod X.law, ∀ᵐ w' ∂X.law.prod X.law,
        A (fillBox lo hi F (ψ w) (film X w')) := by
  obtain ⟨ρ,f,hp,hρ,hf,he⟩ := film_model X
  obtain ⟨Φ,hΦ,hs⟩ := film_shift hρ (-N) 0
  have hh : MeasurePreserving Exchange.half ρ (ρ.map Exchange.half) := ⟨Cell.stored_meas hρ,rfl⟩
  have hl : ρ.map Exchange.half = X.law.map (stored X.N X.B) := by
    rw [← hf.map_eq,Measure.map_map hh.measurable hf.measurable]
    exact Measure.map_congr he
  have hff := hf.prod hf
  have : IsProbabilityMeasure (ρ.map Exchange.half) := Cell.stored_prob hρ
  have hread : ∀ᵐ w ∂X.law.prod X.law, axis (Prod.map f f w) = film X w := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with w h1 h2
    exact Prod.ext h1 h2
  refine ⟨fun w => axis (Φ (Prod.map f f w)),?_,?_,fun A hA => ⟨?_,fun lo hi F => ?_⟩⟩
  · rw [film_prod X,← hl]
    exact (hh.prod hh).comp (hΦ.comp hff)
  · filter_upwards [hff.quasiMeasurePreserving.ae hs,hread] with w h h1 t i e
    rw [← h1]
    exact (h.2 t i _).symm
  · exact (hΦ.comp hff).quasiMeasurePreserving.ae (hA ρ hρ)
  · filter_upwards [(hΦ.comp hff).quasiMeasurePreserving.ae
      (Decent.filling hρ lo hi F (hA ρ hρ))] with w h
    filter_upwards [hff.quasiMeasurePreserving.ae h,hread] with w' h1 h2
    rw [← h2]
    exact h1

lemma usual_axis : Usual X fun Y => RegularAxis Y ∧ FiniteSearch Y := fun _ _ hρ =>
  LineInput.stored_pair hρ

lemma usual_still (t : ℝ) : Usual X fun Y => ∀ k, ¬ Launch Y t k := fun _ _ hρ => Cuts.still hρ t

end TetrominoDeposition.Mix.Many
