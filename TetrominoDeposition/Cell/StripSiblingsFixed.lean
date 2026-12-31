/-
Le Chen. An invariant observable survives the successive insertions. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsFold

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {n : ℕ} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma insert_fixed (X : Fin n → Film → Film → Film)
    (hx : ∀ i, MeasurePreserving (uncurry (X i)) (ρ.prod ρ) ρ)
    {D : Film → ℝ} (hi : ∀ i, unchanged ρ (X i) D) :
    ∀ᵐ p ∂ρ.prod (sample ρ n), D (insertChildren X p) = D p.1 := by
  induction n with
  | zero => exact .of_forall fun p => by simp [insertChildren]
  | succ n ih =>
    have h₁ := (head_mp ρ n).quasiMeasurePreserving.ae (hi 0)
    have h₂ := (advance_mp (hx 0) n).quasiMeasurePreserving.ae
      (ih _ (fun i => hx i.succ) (fun i => hi i.succ))
    filter_upwards [h₁,h₂] with p hp hp'
    rw [insert_succ]
    exact hp'.trans hp

end StripSiblings

end TetrominoDeposition.Cell
