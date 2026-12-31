/-
Le Chen. Marked lists and visits on a common event. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsTarget
public import TetrominoDeposition.Cell.StripGridTarget
public import TetrominoDeposition.Cell.StripCostTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- The list maximum is weighted by the parent flag before restriction
to U. Visits on U use the one maximizing word on the original film.
The two counts and the finite fourth moment are the inputs of StripCost. -/
def StripMarked : Prop :=
  ∀ᶠ H : ℝ in atTop,
    let A := base H
    let R := periodRatio H
    ∀ (j n W L K : ℕ) (T s l : Time) (S w₀ w₁ C₀ C π : ℝ),
      (n:ℝ) = A^2000 → (n:Time)*l = s → (j:Time)*s = T →
      0 < S → 0 < w₁ → w₁ ≤ W → A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
      1 ≤ C → 7*C₀ ≤ C → 0 ≤ π →
      let t := fun i : Fin j => (i.val:Time)*s
      let h := fun k : Fin n => (k.val:Time)*l
      let a := fun i k => t i + h k
      let B := A^2*S
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        ∀ (v : ℝ → ℝ) (r u ν : ℝ) (U : Set Film) (Φ : Catalogue → ℝ),
          NullMeasurableSet U ρ → ρ.real U ≤ C*π →
          (∀ᵐ f ∂ρ, f ∈ U → partitionControl (frames f) (marks (flags f))
            v r u ν C₀ A R S w₁ w₀ T l (j*n)) →
          MemLp (Φ ∘ tape) 2 ρ →
          ∀ (p : Fin j → Fin n → SlideList) (w : Fin j → Film → ℝ)
            (Z : Fin j → Fin n → Counts × Bits → ℝ),
            (∀ i k, endsBy (p i k) l) →
            (∀ i, Measurable (w i) ∧ ρ.real {f | w i f = 1} ≤ C*π ∧
              ∀ k f g, w i (refreshChild (a i k) l (p i k) f g) = w i f) →
            (∀ i k, Measurable (Z i k) ∧ (∀ᵐ f ∂ρ,
              Z i k (frames f,flags f) = clippedChild ρ tape Φ (t i) s (h k) l B (tape f) ∧
              |Z i k (frames f,flags f)| ≤ 2*B)) →
            let D := fun i k => filmDiff ρ (a i k) l (p i k) W L (Z i k)
            let E := fun i k => filmVisit T (a i k) l u ν W
            let F := fun i => {f | w i f = 1}
            let M := fun i => stripMark (D i) A S
            let d := ⌊2*(n:ℝ)*A^100⌋₊
            let Y := fun i => (F i).indicator (fun f => (markLength (M i) K d f:ℝ))
            let Hit := fun i k => U ∩ F i ∩ stripHit K (E i k) (M i k)
            let e := fun i k f => ∑ x ∈ shifts K, D i k x f ^ 2
            (∀ i, Integrable (Y i) ρ ∧ (∫ f, Y i f ∂ρ) ≤ 2*C*π*n*A^(-(65:ℝ))) ∧
            (∀ i, NullMeasurableSet (F i) ρ ∧ ∀ k,
              (∀ x ∈ shifts K, NullMeasurableSet (E i k x) ρ ∧ Integrable (D i k x) ρ) ∧
              NullMeasurableSet (Hit i k) ρ ∧
              IntegrableOn (fun f => e i k f ^ 2) (F i) ρ ∧
              (∫ f in F i, e i k f ^ 2 ∂ρ) ≤ 96*C*π*B^4) ∧
            (∑ i, ∑ k, ∑ x ∈ shifts K, ρ.real (U ∩ F i ∩ E i k x)) ≤ C^2*π*A*j*n ∧
            (∑ i, ∑ k, ρ.real (Hit i k)) ≤ (C^2+2*C)*π*j*n*A^(-(65:ℝ))

end TetrominoDeposition.Cell
