/-
Le Chen. Independent child fields with their joint realization and moments. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsEnergy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripSiblings

theorem stripSiblings : StripSiblings := by
  intro α ρ _ hc t s l n W L B Φ hs hW hB hΦ h a v Z hv hz X Λ D Y
  have hx (k : Fin n) : MeasurePreserving (uncurry (X k)) (ρ.prod ρ) ρ :=
    refreshChild_mp hc _ _ _
  have hm (k : Fin n) := moments hc (a k) (hv k) hW hB (hz k).1
    ((hz k).2.mono fun _ hf => hf.2) L
  have hd : ∀ k i, Measurable (D k i) := fun k => (hm k).1
  refine ⟨insert_mp X hx,hd,joint hc t hs hW hB hΦ L v Z hv hz,
    independent X hx D hd,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun k => (hm k).2)] with f hf
    have hy (k : Fin n) : bounds Λ (Y f k) B L :=
      pull (hf k) (measurePreserving_eval (fun _ : Fin n => ρ) k)
    exact ⟨fun k => (hy k).1,fun k => (hy k).2⟩
  · intro w hw hi F
    exact ⟨insert_flag X w hi,fun k => weighted (hx k) (hd k) (hm k).2 hw (hi k)⟩

end TetrominoDeposition.Cell
