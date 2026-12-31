/-
Le Chen. S6 insertion. The finite ordered transport inequality. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeOrder
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

variable {X : Type} [Preorder X] [Fintype X]

/-- Replace a test on the first marginal by its increasing envelope.
The sum bound on ordered pairs then holds at each point. -/
private lemma cube_envelope (f g : X → ℝ) (u : ℝ)
    (h : ∀ x y, x ≤ y → f x + g y ≤ u) :
    ∃ a : X → ℝ, Monotone a ∧ f ≤ a ∧ ∀ y, a y + g y ≤ u := by
  classical
  have m (y : X) : ∃ x : X, x ≤ y ∧ ∀ z, z ≤ y → f z ≤ f x := by
    let s := Finset.univ.filter (fun z : X => z ≤ y)
    have hs (z : X) : z ∈ s ↔ z ≤ y := by simp [s]
    obtain ⟨x,hx,hmax⟩ := s.exists_max_image f ⟨y,(hs y).mpr le_rfl⟩
    exact ⟨x,(hs x).mp hx,fun z hz => hmax z ((hs z).mpr hz)⟩
  choose r hr hm using m
  exact ⟨fun y => f (r y),fun x y hxy => hm y (r x) ((hr x).trans hxy),
    fun x => hm x x le_rfl,fun y => h _ _ (hr y)⟩

lemma cube_dual [OrderBot X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set X, IsUpperSet A → μ A ≤ ν A)
    (f g : X → ℝ) (u : ℝ) (hp : ∀ x y, x ≤ y → f x + g y ≤ u) :
    (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ u := by
  obtain ⟨a,ha,hf,hu⟩ := cube_envelope f g u hp
  have h₁ : (∫ x, f x ∂μ) ≤ ∫ x, a x ∂ν :=
    (integral_mono (.of_finite : Integrable f μ) .of_finite hf).trans (cube_integral h a ha)
  have h₂ : (∫ x, a x + g x ∂ν) ≤ ∫ _ : X, u ∂ν :=
    integral_mono .of_finite .of_finite hu
  rw [integral_add (.of_finite : Integrable a ν) (.of_finite : Integrable g ν),
    integral_const,probReal_univ,one_smul] at h₂
  exact (add_le_add_left h₁ _).trans h₂

end TetrominoDeposition.Shells.Insertion
