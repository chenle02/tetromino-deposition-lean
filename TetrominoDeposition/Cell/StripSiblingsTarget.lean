/-
Le Chen. Independent strip fields after refreshing all children of one parent. Book, Chapter
14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripVisitsTarget
public import TetrominoDeposition.Cell.StripClipTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Chord

/-- Insert the children in chronological order. The coordinate g k is
a fresh film in the moving coordinates of child k. -/
def insertChildren {n : ℕ} (X : Fin n → Film → Film → Film)
    (p : Film × (Fin n → Film)) : Film :=
  (List.ofFn (fun k : Fin n => k)).foldl (fun f k => X k f (p.2 k)) p.1

end Chord

/-- The clipped variables are versions from StripClip. For a fixed
original film the fields read with separate fresh children are independent.
Their joint values agree with the fields read on one refreshed film.
The last estimate is on the original law under the parent flag. -/
def StripSiblings : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    ∀ (t s l : Time) (n W L : ℕ) (B : ℝ) (Φ : Catalogue → ℝ),
      (n:Time)*l = s → 0 < W → 0 ≤ B → MemLp (Φ ∘ tape) 2 ρ →
      let h := fun k : Fin n => (k.val:Time)*l
      let a := fun k => t+h k
      ∀ (v : Fin n → SlideList) (Z : Fin n → Counts × Bits → ℝ),
        (∀ k, endsBy (v k) l) →
        (∀ k, Measurable (Z k) ∧ (∀ᵐ f ∂ρ,
          Z k (frames f,flags f) = clippedChild ρ tape Φ t s (h k) l B (tape f) ∧
          |Z k (frames f,flags f)| ≤ 2*B)) →
        let X := fun k => refreshChild (a k) l (v k)
        let Λ := Measure.pi (fun _ : Fin n => ρ)
        let D := fun k => filmDiff ρ (a k) l (v k) W L (Z k)
        let Y := fun f k i (g : Fin n → Film) => D k i (X k f (g k))
        MeasurePreserving (insertChildren X) (ρ.prod Λ) ρ ∧
        (∀ k i, Measurable (D k i)) ∧
        (∀ᵐ p ∂ρ.prod Λ, ∀ k i, D k i (insertChildren X p) = Y p.1 k i p.2) ∧
        (∀ f, iIndepFun (fun k g i => Y f k i g) Λ) ∧
        (∀ᵐ f ∂ρ, (∀ k i, Measurable (Y f k i) ∧
          (∀ᵐ g ∂Λ, |Y f k i g| ≤ 4*B) ∧
          (∫ g, Y f k i g ^ 2 ∂Λ) ≤ 4*B^2 / (2*(L:ℝ)+1)) ∧
          ∀ k (J : Finset ℤ), (∫ g, (∑ i ∈ J, Y f k i g ^ 2)^2 ∂Λ) ≤ 96*B^4) ∧
        ∀ w : Film → ℝ, Measurable w → (∀ k f g, w (X k f g) = w f) →
          let F := {f | w f = 1}
          (∀ p, w (insertChildren X p) = w p.1) ∧
          ∀ k (J : Finset ℤ),
            let e := fun f => ∑ i ∈ J, D k i f ^ 2
            IntegrableOn (fun f => e f ^ 2) F ρ ∧
            (∫ f in F, e f ^ 2 ∂ρ) ≤ 96 * ρ.real F * B^4

end TetrominoDeposition.Cell
