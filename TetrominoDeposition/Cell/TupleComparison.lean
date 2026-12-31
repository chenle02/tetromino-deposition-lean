module

public import TetrominoDeposition.Cell.SeparateAll

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}
variable [Fintype ι] [Fintype κ] [∀ i, Fintype (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, LinearOrder (X i)] (up : Bool) {A : Set (κ → Certificate X)}

theorem compare_tuples (hs : ∀ c ∈ A, Separate c) :
    Measure.pi μ {x | Succeeds up A (fun _ => x)} ≤
      (Measure.pi (fun _ : κ => Measure.pi μ)) {y | Succeeds up A y} := by
  cases isEmpty_or_nonempty κ with
  | inr h => exact use_base μ up hs h.some
  | inl h =>
    have he (y : κ → ∀ i, X i) : Succeeds up A y ↔ A.Nonempty :=
      ⟨fun ⟨c,hc,_⟩ => ⟨c,hc⟩, fun ⟨c,hc⟩ => ⟨c,hc,fun j => isEmptyElim j⟩⟩
    by_cases ha : A.Nonempty <;> simp [he,ha]

lemma force_each (hs : ∀ c ∈ A, Separate c) (F : κ → Set (∀ i, X i))
    (hf : ∀ c ∈ A, ∀ j x, Accepts up (c j) x → x ∈ F j) :
    Measure.pi μ {x | Succeeds up A (fun _ => x)} ≤ ∏ j, Measure.pi μ (F j) := by
  refine (compare_tuples μ up hs).trans ?_
  rw [← Measure.pi_pi (fun _ : κ => Measure.pi μ) F]
  apply measure_mono
  rintro y ⟨c,hc,hy⟩ j _
  exact hf c hc j (y j) (hy j)

end TetrominoDeposition.Cell
