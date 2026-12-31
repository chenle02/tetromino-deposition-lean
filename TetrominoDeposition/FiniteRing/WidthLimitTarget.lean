/-
Le Chen. T:width-limit. The width at bounded time. Book, Chapter 6. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.LineModelTarget
public import TetrominoDeposition.Ring.VarianceProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TetrominoDeposition.FiniteRing

open Graphical LineVariance TetrominoDeposition.Ring

/-- L¹ convergence to a constant allows the sampling space to vary with the ring. -/
def WidthL1 {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ℝ) : Prop :=
  (∀ i, Integrable (X i) (P i)) ∧
  Tendsto (fun i => ∫ ω, |X i ω - a| ∂P i) atTop (𝓝 0)

/-- Both limits are at the same fixed line time, even for a varying launch density. -/
def WidthLimit.{u,v} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (t : Time)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    MemLp (fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ)) 2 P ∧
    ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      let L := fun i => 2 * m i + 1
      (∀ i, Admissible (L i) μ) →
      ∀ (S : ℕ → Type v) [∀ i, MeasurableSpace (S i)]
        (Q : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (Q i)],
        (∀ (R : ∀ i, S i → SiteCounts (L i)) (M : ∀ i, S i → ℕ → Mark),
          (∀ i, RingClocks (Q i) (R i) ∧ RingMarks μ (Q i) (M i) ∧
            IndepFun (R i) (M i) (Q i)) →
          WidthL1 Q (fun i ω => widthSq (rankedProfile t (R i ω, M i ω)))
            (lineVariance P N B t)) ∧
        (∀ j : ℕ → ℕ, Tendsto (fun i => (j i : ℝ) / (L i : ℝ)) atTop (𝓝 (t : ℝ)) →
          ∀ (X : ∀ i, S i → Fin (j i) → ZMod (L i)) (G : ∀ i, S i → Fin (j i) → Mark),
            (∀ i, CountRun μ (Q i) (j i) (X i) (G i)) →
            WidthL1 Q (fun i ω => widthSq (dropProfile (X i ω) (G i ω)))
              (lineVariance P N B t))

end TetrominoDeposition.FiniteRing
