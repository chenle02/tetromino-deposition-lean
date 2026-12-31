/-
Le Chen. Monotonicity in the splitting parameter at a single random proposal. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.EmitPair
public import TetrominoDeposition.Ring.EmitAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

lemma emit_mono {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {θ η : unitInterval} (hθη : θ ≤ η) {A : Set (ZMod (2*L))}
    (hA : ∀ i, twin i ∈ A ↔ i ∈ A)
    (hf : ∀ a, μ {a} ≠ 0 → 5 ≤ L ∨ (3 ≤ L ∧ isCell a))
    (hp : PairInsertion) (v : Option Visit) (f g : Surface (2*L)) (s : ℝ)
    (u w : List (Letter (2*L))) :
    (∫ z, prize v f g s (u ++ emit A z ++ w) ∂slotLaw (2*L) θ μ) ≤
      ∫ z, prize v f g s (u ++ emit A z ++ w) ∂slotLaw (2*L) η μ := by
  let H (z : Slot (2*L)) := prize v f g s (u ++ emit A z ++ w)
  have hi (q : unitInterval) : Integrable H
      (((uniformOn Set.univ).prod (bernoulliMeasure true false q)).prod μ) :=
    Integrable.of_finite
  change (∫ z, H z ∂slotLaw (2*L) θ μ) ≤ ∫ z, H z ∂slotLaw (2*L) η μ
  unfold slotLaw
  rw [integral_prod_symm H (hi θ), integral_prod_symm H (hi η)]
  refine integral_mono_ae Integrable.of_finite Integrable.of_finite
    (ae_iff_of_countable.mpr ?_)
  intro a ha
  exact emit_average (L := L) hθη (fun p => H (p,a)) (emit_pair hA (hf a ha) hp v f g s u w)

end TetrominoDeposition.Ring
