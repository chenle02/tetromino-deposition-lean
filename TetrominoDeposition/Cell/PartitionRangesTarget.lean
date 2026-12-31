/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PrescribedTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Relative position at forward time t for a path ending at zero at time L. -/
def relativeSite (L : Time) (ν : ℝ) (t : Time) (z : ℤ) :=
  (z:ℝ)-ν*((L:ℝ)-t)

/-- Include all ways to split the piece at a time in [a,b].
A launch at the cut belongs to the earlier clock interval. Enlarge by
one site on either side to include the opposite position at a jump. -/
def piecePositions (n : Counts) (m : Marks) (L : Time) (ν : ℝ)
    (a b : Time) (x y k : ℤ) : Set ℝ :=
  {p | ∃ t ∈ Icc a b, ∃ z : ℤ, ∃ i ∈ weightsAt n m a t x z,
    ∃ j ∈ weightsAt n m t b z y, k = i+j ∧ |p-relativeSite L ν t z| ≤ 1}

def piecePay (u : ℝ) (x y k : ℤ) := (k:ℝ)+u*((x:ℝ)-y)

/-- In increasing physical time, endpoint and reward on every piece.
There is no restriction on ties, or on the initial site. -/
def optimalPieces (n : Counts) (m : Marks) (u : ℝ) (L s : Time)
    (j : ℕ) (x k : ℕ → ℤ) :=
  x j = 0 ∧
  (∀ i < j, k i ∈ weightsAt n m ((i:Time)*s) (((i+1:ℕ):Time)*s) (x i) (x (i+1))) ∧
  ∑ i ∈ Finset.range j, piecePay u (x i) (x (i+1)) (k i) =
    lineScore n m 0 (initialWindow L) .output u

/-- A diameter bound per piece, valid even for the union over all
internal choices with those endpoints and that reward. -/
def partitionControl (n : Counts) (m : Marks) (v : ℝ → ℝ)
    (a u ν C A R S W W₀ : ℝ) (L s : Time) (j : ℕ) :=
  ∀ x k : ℕ → ℤ, optimalPieces n m u L s j x k →
    ∃ d : ℕ → ℝ,
      (∑ i ∈ Finset.range j, (1+d i/W)) ≤ C*A*j ∧
      ∀ i < j,
        let Z := piecePositions n m L ν ((i:Time)*s) (((i+1:ℕ):Time)*s) (x i) (x (i+1)) (k i)
        let I := tiltLoss v a s ((x i:ℝ)-x (i+1)) u
        0 ≤ d i ∧
        (∀ p ∈ Z, |p| ≤ R^4*W₀) ∧ (∀ p ∈ Z, ∀ q ∈ Z, |p-q| ≤ d i) ∧
        I ≤ R^4*S ∧
        piecePay u (x i) (x (i+1)) (k i) ≤ (s:ℝ)*v u-I+C*A*S

end Chord

open Chord

/-- Conditional on the same slope margin and usable envelope as
Prescribed. The constant C precedes H. The cutoff in T is independent
of K and ζ. Each probability bound is for one deterministic test. -/
def PartitionRanges.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let R := periodRatio H
          let q := momentOrder H
          ∀ᶠ T : ℝ in atTop, ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable P N M h a q →
            ∀ u r : ℝ, Relevant h v a u T r →
              let S := fun t => heightScale h v a u t r
              let W := fun t => widthScale h v a u t r
              let π := r^(-q)
              ∀ s : Time, (s:ℝ) ∈ Icc (T/R) (2*T) →
                (∀ t : Time, ∀ X : ℝ,
                  P.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X+R^8*W T) ∧
                    (s:ℝ)*v u+C*A*S s <
                      lineScore (N ω) (marks (M ω)) z ⟨(t,t+s),le_self_add⟩ .output u}
                    ≤ R^(-(12000:ℝ))*π) ∧
                ∀ ν : ℝ, (∀ w : ℝ, v u+ν*(w-u) ≤ v w) →
                  ∀ j : ℕ, 0 < j →
                    let L : Time := (j:Time)*s
                    (L:ℝ) ∈ Icc T (2*T) →
                    ∃ F : Set Ω, MeasurableSet F ∧ P.real F ≤ R^(-(12000:ℝ))*π ∧
                      ∀ ω ∉ F, partitionControl (N ω) (marks (M ω)) v a u ν
                        C A R (S s) (W s) (W T) L s j

end TetrominoDeposition.Cell
