/-
Le Chen. Poisson estimates at a supplied match, including stationary width. Book P:rc-poisson,
Chapter 17, which also has the transfer to a fixed count.
-/
module

public import TetrominoDeposition.Ring.Crossover.Target
public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.Lift.RingLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical Crossover

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace PoissonEstimates

variable {L : ℕ} [NeZero L] {Ω : Type u} [MeasurableSpace Ω]

/-- A single observation. Keep the whole word for the independent
last interval used at fixed count. No coupling across times is required. -/
def prefixLaw (α : unitInterval) (P : Measure Ω) (w : Ω → List (Letter L)) (t : Time) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw α)) Z →
    ∀ J : S → ℕ, Measurable J → IndepFun J Z Q → HasLaw J (poissonMeasure (L*t)) Q →
      IdentDistrib (fun ξ => (List.range (J ξ)).map (Z ξ)) w Q P

/-- Statistics includes integrable squared width, second moments and V = D + U.
Both rows include the match. The centred fourth norms are retained for row 6. -/
def table (P : Measure Ω) (H : Ω → Surface L) (B : ℝ → ℝ) (T t k K : ℝ) : Prop :=
  let X := fun ω => H ω 0
  let Y := mean ∘ H
  let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
  let Y₀ := fun ω => Y ω - ∫ ξ, Y ξ ∂P
  let D := ∫ ω, widthSq (H ω) ∂P
  let V := variance X P
  let U := variance Y P
  let W := (B t)^2
  let l := (L : ℝ)
  Statistics P H ∧ Integrable X P ∧ Integrable Y P ∧ MemLp X₀ 4 P ∧ MemLp Y₀ 4 P ∧
    (t ≤ T →
      bounds k K D W ∧ bounds k K V W ∧ bounds k K U (W^2/l) ∧
      lpNorm X₀ 4 P ≤ K * B t ∧ lpNorm Y₀ 4 P ≤ K * W / Real.sqrt l) ∧
    (T ≤ t →
      bounds k K D l ∧ bounds k K V (l*t/T) ∧ bounds k K U (l*t/T) ∧
      lpNorm X₀ 4 P ≤ K * B T * Real.sqrt (t/T) ∧
      lpNorm Y₀ 4 P ≤ K * B T * Real.sqrt (t/T))

end PoissonEstimates

/-- P:rc-poisson on the marked word started flat. The inputs are those
of LateLower. The thresholds and both constants serve every realization,
every match, both time ranges and the common stationary law. -/
def PoissonEstimates.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      ∀ (δ t₁ : ℝ) (q : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < q D) →
      ∃ (S : ℝ) (L₀ : ℕ) (k K : ℝ), t₀ ≤ S ∧ 6 ≤ L₀ ∧ 0 < k ∧ k ≤ K ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          Box.lineShortfall P N M v B δ t₁ q →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
            S ≤ T ∧
            (∃ π : Measure (Surface L), Stationary (Cell.cellLaw α) π ∧
              TimeStationary (Cell.cellLaw α) π ∧ Integrable widthSq π ∧
              bounds k K (saturated π) (L:ℝ)) ∧
            ∀ t : Time,
              let w := fun ω => Lift.word L (N ω) (M ω) t
              PoissonEstimates.prefixLaw α P w t ∧
                (S ≤ (t:ℝ) → PoissonEstimates.table P (fun ω => run (w ω) 0) B T t k K)

end TetrominoDeposition.Ring
