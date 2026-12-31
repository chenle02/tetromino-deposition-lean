/-
Le Chen. P:sh-chord A4c. Siblings, travel and the single-division estimate. Book, Chapters 14
and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitsTarget
public import TetrominoDeposition.Sh.Chord.MedianIteration.IterationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

namespace Marked

/-- Insert the children in chronological order. The coordinate g k is
a fresh film in the moving coordinates of child k. -/
def insertChildren {n : ℕ} (X : Fin n → Film → Film → Film)
    (p : Film × (Fin n → Film)) : Film :=
  (List.ofFn (fun k : Fin n => k)).foldl (fun f k => X k f (p.2 k)) p.1

end Marked

/-- The vectors of strip differences for distinct children become
independent on fresh coordinates. Their joint values agree with those
on one refreshed film. The last bound integrates against the flag. -/
def MarkStripSiblings : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Marked.Film) [IsProbabilityMeasure ρ],
    Inputs μ ρ Marked.frames Marked.flags →
    ∀ (t s l : Time) (n W L : ℕ) (B : ℝ) (Φ : Catalogue → ℝ),
      (n:Time)*l = s → 0 < W → 0 ≤ B → MemLp (Φ ∘ Marked.tape) 2 ρ →
      let h := fun k : Fin n => (k.val:Time)*l
      let a := fun k => t+h k
      ∀ (v : Fin n → SlideList) (Z : Fin n → Catalogue → ℝ),
        (∀ k, endsBy (v k) l) →
        (∀ k, Measurable (Z k) ∧ (∀ᵐ f ∂ρ,
          Z k (Marked.tape f) = clippedChild ρ Marked.tape Φ t s (h k) l B (Marked.tape f) ∧
          |Z k (Marked.tape f)| ≤ 2*B)) →
        let X := fun k => Marked.refreshChild (a k) l (v k)
        let Λ := Measure.pi (fun _ : Fin n => ρ)
        let D := fun k => Marked.filmDiff ρ (a k) l (v k) W L (Z k)
        let Y := fun f k i (g : Fin n → Marked.Film) => D k i (X k f (g k))
        MeasurePreserving (Marked.insertChildren X) (ρ.prod Λ) ρ ∧
        (∀ k i, Measurable (D k i)) ∧
        (∀ᵐ p ∂ρ.prod Λ, ∀ k i, D k i (Marked.insertChildren X p) = Y p.1 k i p.2) ∧
        (∀ f, iIndepFun (fun k g i => Y f k i g) Λ) ∧
        (∀ᵐ f ∂ρ, (∀ k i, Measurable (Y f k i) ∧
          (∀ᵐ g ∂Λ, |Y f k i g| ≤ 4*B) ∧
          (∫ g, Y f k i g ^ 2 ∂Λ) ≤ 4*B^2 / (2*(L:ℝ)+1)) ∧
          ∀ k (J : Finset ℤ), (∫ g, (∑ i ∈ J, Y f k i g ^ 2)^2 ∂Λ) ≤ 96*B^4) ∧
        ∀ w : Marked.Film → ℝ, Measurable w → (∀ k f g, w (X k f g) = w f) →
          let F := {f | w f = 1}
          (∀ p, w (Marked.insertChildren X p) = w p.1) ∧
          ∀ k (J : Finset ℤ),
            let e := fun f => ∑ i ∈ J, D k i f ^ 2
            IntegrableOn (fun f => e f ^ 2) F ρ ∧
            (∫ f in F, e f ^ 2 ∂ρ) ≤ 96 * ρ.real F * B^4

/-- The deterministic count and travel bounds for a single optimizing
route, allowing an arbitrary subset of the visited indices in each child.
The positive width w in the range input is the unrounded one. -/
def MarkStripGrid : Prop :=
  ∀ (N : Counts) (J : Marks) (T s : Time) (p n W : ℕ) (v : ℝ → ℝ)
    (m₀ a u ν C A R S w w₀ : ℝ) (h : List ℤ × ℤ × ℤ),
    0 < w → w ≤ W → T = ((p*n:ℕ):Time)*s →
    h ∈ routes N J 0 T 0 → pay .output (m₀+u) h.2 = recordScore T (m₀+u) (N,J) →
    markControl N J v m₀ a u ν C A R S w w₀ T s (p*n) →
    ∀ E : Fin p → Fin n → Set ℤ,
      (∀ i k, ∀ x ∈ E i k,
        let r := ((i.val*n+k.val:ℕ):Time)*s
        ¬ Marked.clearRoute (Marked.halo T r s ν W x) N J true T 0 h.1 h.2.1 h.2.2) →
      ∃ ℓ : Fin p → Fin n → ℕ, (∑ i, ∑ k, (ℓ i k:ℝ)) ≤ 13*C*A*p*n ∧
        ∀ i, (∀ k, (E i k).Finite ∧ (E i k).ncard ≤ ℓ i k) ∧
          ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
            ∀ x : Fin (j+1) → ℤ, (∀ k, x k ∈ E i (f k)) →
              (∑ k : Fin j, (x k.succ - x k.castSucc).natAbs) ≤ 2 * ∑ k, ℓ i k

/-- One bound for all divisions after the choice of constants.
Use the actual tilt m₀+u for each score and the centred v in markControl. -/
def MarkStripDivision : Prop :=
  ∀ D₀ C₀ : ℝ, 1 ≤ D₀ → 1 ≤ C₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ H : ℝ in atTop,
      let A := base H
      let R := periodRatio H
      ∀ (j n W L K : ℕ) (T s l : Time),
        0 < T → 0 < j → 0 < n → (j:Time)*s = T → (n:Time)*l = s →
        (n:ℝ) = A^2000 → (j:ℝ)*n ≤ R →
        A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
        ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Marked.Film) [IsProbabilityMeasure ρ],
          Inputs μ ρ Marked.frames Marked.flags →
          ∀ (v : ℝ → ℝ) (m₀ r u ν : ℝ) (b : Bool) (m z q π S S₁ M w₀ w₁ : ℝ),
            let B := A^2*S₁
            let Y := recordScore T (m₀+u) ∘ Marked.tape
            let G := rampTail b m z q ∘ recordScore T (m₀+u)
            let X := G ∘ Marked.tape
            let t := fun i : ℕ => (i:Time)*s
            let a := fun i (k : ℕ) => t i + (k:Time)*l
            0 < z → 8 ≤ q → 0 < π → 0 < S → 0 < S₁ →
            B ≤ 2*S → (j:ℝ)*n*S₁^2 ≤ 4*S^2 → M < z/q →
            0 < w₁ → w₁ ≤ W → 0 ≤ w₀ → R^4*w₀ + 4 < (K:ℝ)*W →
            rampMoment ρ X z q π D₀ S →
            sideMass ρ Y b m ((1-2/q)*z) ≤ D₀*π →
            sideMass ρ Y b m ((1-3/q)*z) ≤ D₀*π →
            (∀ i < j, Marked.childChanges ρ μ T (t i) s (m₀+u) b m z q M R π D₀ S) →
            (∀ i < j, ∀ k < n, Marked.childChanges ρ μ T (a i k) l (m₀+u) b m z q B R π D₀ S) →
            (∀ x ∈ shifts L,
              let Z := fun i => G ∘ slideRecord (t i) s (x*(W:ℤ)) ∘ Marked.tape
              (∑ i ∈ Finset.range j, ∫ f, (X f - Z i f)^2 ∂ρ) ≤
                D₀*A^(-(590:ℝ))*S^2*π) →
            (∃ F : Set Marked.Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
              ∀ f ∉ F, markControl (Marked.frames f) (Marked.flags f) v m₀ r u ν
                C₀ A R S₁ w₁ w₀ T l (j*n)) →
            childEnergy ρ Marked.tape G s l j n ≤ C*A^(-(10:ℝ))*π*S^2

/-- The last conjunct is the estimate used by A5. -/
def MarkStripClosing.{w} : Prop :=
  MarkStripSiblings ∧ MarkStripGrid ∧ MarkStripDivision ∧ MarkStripIteration.{w}

end TetrominoDeposition.Sh.Link
