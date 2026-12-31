/-
Le Chen. L:one-map, L:attractive and T:independence. Book, Chapter 2.
-/
module

public import TetrominoDeposition.Graphical.Reader
public import TetrominoDeposition.Ring.SpreadTarget
public import TetrominoDeposition.Ring.VarianceProof
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Later.Basic

open Graphical _root_.TetrominoDeposition.Ring

/-- L:one-map. The finite product carries its sup norm. The last two
clauses identify the update on physical heights, on and off the footprint. -/
def OneMap : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ a : Letter L, Landing.width a.2 < L →
    (∀ h k : Surface L, h ≤ k → launch h a ≤ launch k a) ∧
    (∀ (h : Surface L) (d : ℝ), launch (fun x => h x + d) a = fun x => launch h a x + d) ∧
    (∀ h k : Surface L, ‖launch h a - launch k a‖ ≤ ‖h - k‖) ∧
    (∀ (h : ZMod L → ℕ) j, j ∈ footprint a.2 →
      launch (fun x => h x) a (a.1 + j) = raise a.2 j (fun c => h (a.1 + c))) ∧
    ∀ (h : Surface L) (x : ZMod L), (∀ j ∈ footprint a.2, a.1 + j ≠ x) →
      launch h a x = h x

/-- L:attractive. The event is common to all marks, times and profiles.
Every finite uniform bound on the initial differences is preserved. -/
def Attractive : Prop :=
  ∀ n : Counts, good n → ∀ (b : Marks) (s t : Time), s ≤ t →
    let U := fun h => flow raise n b s h t
    (∀ h k : Profile ℕ, h ≤ k → U h ≤ U k) ∧
    (∀ (h : Profile ℕ) (d : ℤ), (∀ x, 0 ≤ (h x : ℤ) + d) →
      ∀ x, (U (fun y => ((h y : ℤ) + d).toNat) x : ℤ) = (U h x : ℤ) + d) ∧
    ∀ (h k : Profile ℕ) (δ : ℝ), (∀ x, |(h x : ℝ) - k x| ≤ δ) →
      ∀ x, |(U h x : ℝ) - U k x| ≤ δ

/-- T:independence. The Poisson experiment uses one pair of clock and mark
records for the whole path. The fixed-count experiment uses finite arrays. -/
def RingIndependence.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    interactionMass μ = μ.real {g : Mark | 2 ≤ Landing.width g ∨ g.2 = true} ∧
    (interactionMass μ = 0 ↔
      ∀ g : Mark, μ {g} ≠ 0 → g = (19, false) ∨ g = (1, false)) ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P],
      (∀ (N : S → SiteCounts L) (G : S → ℕ → Mark),
        RingClocks P N → RingMarks μ P G → IndepFun N G P →
        let H := fun (x : ZMod L) (ω : S) (t : Time) => rankedProfile t (N ω, G ω) x
        (iIndepFun H P ↔ interactionMass μ = 0) ∧
        (0 < interactionMass μ → ∀ x z : ZMod L, z = x + 1 ∨ z = x - 1 →
          ∀ t : Time, 0 < t → ¬ IndepFun (fun ω => H x ω t) (fun ω => H z ω t) P)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (X : S → Fin n → ZMod L) (G : S → Fin n → Mark),
        CountRun μ P n X G → ¬ iIndepFun (fun x ω => dropProfile (X ω) (G ω) x) P

end TetrominoDeposition.Later.Basic
