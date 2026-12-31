/-
Le Chen. Shared hypotheses and conclusions for the ring crossover. Book, Chapter 17. See also
Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Ring.Crossover.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical Crossover

/-- Use one flat line solution at the given sticky fraction. Compare its
variance with the physical squared scale and test the same variance against
the requested growth bound. The two thresholds may differ. -/
def LineVarianceInput.{u} (α : unitInterval) (B : ℝ → ℝ)
    (claim : (ℝ → ℝ) → Prop) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (N : Ω → Counts) (M : Ω → Cell.Bits) (H : Ω → ℤ → Time → ℕ),
    MarkedClocks α P N M ∧ FlatSolution P N M H ∧
      let Y := fun (t : ℝ) (ω : Ω) => (H ω 0 t.toNNReal : ℝ)
      let V := fun t => variance (Y t) P
      (∃ k K s : ℝ, 0 < k ∧ 0 < K ∧ 1 ≤ s ∧ ∀ t : ℝ, s ≤ t →
        MemLp (Y t) 2 P ∧ bounds k K (V t) ((B t)^2)) ∧ claim V

/-- The lower growth bound in E:rc-noise. -/
def NoiseLower (V : ℝ → ℝ) : Prop :=
  ∃ η k s : ℝ, 0 < η ∧ 0 < k ∧ 1 ≤ s ∧ ∀ t : ℝ, s ≤ t →
    k * t^(1/2 + η) ≤ V t

/-- The two bounds of T:tt-order in physical time. -/
def LinePower (V : ℝ → ℝ) : Prop :=
  ∃ k K s : ℝ, 0 < k ∧ 0 < K ∧ 1 ≤ s ∧ ∀ t : ℝ, s ≤ t →
    bounds k K (V t) (t^(2/3:ℝ))

/-- E:rc-table in the original line scales. The two rows both apply at T. -/
def ScaleTable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : Ω → Surface L) (B : ℝ → ℝ) (T t k K : ℝ) : Prop :=
  let D := ∫ ω, widthSq (H ω) ∂P
  let V := variance (fun ω => H ω 0) P
  let U := variance (mean ∘ H) P
  let W := (B t)^2
  let l := (L : ℝ)
  Integrable (widthSq ∘ H) P ∧ MemLp (fun ω => H ω 0) 2 P ∧ MemLp (mean ∘ H) 2 P ∧
    (t ≤ T → bounds k K D W ∧ bounds k K V W ∧ bounds k K U (W^2/l)) ∧
    (T ≤ t → bounds k K D l ∧ bounds k K V (l*t/T) ∧ bounds k K U (l*t/T))

/-- The flat tables and the two limits at each clock. Each count is
independent of the whole stream at its observation time. -/
def ScaleExperiments.{u} (L : ℕ) [NeZero L] (α : unitInterval)
    (B : ℝ → ℝ) (T s k K σ₂ : ℝ) : Prop :=
  let μ := Cell.cellLaw α
  let γ := launchSpeed L μ
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Stream L), IID P (letterLaw L μ) Z →
    let F := fun (n : ℕ) (ω : Ω) => height (Z ω) n
    (∀ n : ℕ, s ≤ (n:ℝ)/L → ScaleTable P (F n) B T ((n:ℝ)/L) k K) ∧
    limits P F (fun n => (n:ℝ)) σ₂ ∧
    ∀ J : Time → Ω → ℕ,
      (∀ t, Measurable (J t) ∧ IndepFun (J t) Z P ∧ HasLaw (J t) (poissonMeasure (L*t)) P) →
      let H := fun (t : Time) (ω : Ω) => F (J t ω) ω
      (∀ t : Time, s ≤ (t:ℝ) → ScaleTable P (H t) B T t k K) ∧
      limits P H (fun t => (t:ℝ)) ((L:ℝ) * (σ₂ + γ^2))

/-- T:rc-scales for fixed positive α and the supplied B. The physical
inverse identity and the full ordered speed inequalities hold on every
marked realization. Each large width has one match and one variance rate
per launch shared by every experiment. -/
def ScaleEstimates.{u} (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  InputsExist.{u} α ∧
  ∃ (L₀ : ℕ) (s k K : ℝ), 6 ≤ L₀ ∧ 1 ≤ s ∧ 0 < k ∧ k ≤ K ∧
    (∀ t : ℝ, s ≤ t → 0 < B t) ∧ MonotoneOn B (Set.Ici s) ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      let μ := Cell.cellLaw α
      let l := (L : ℝ)
      let γ := launchSpeed L μ
      let small := l * γ
      let large := ((2*L : ℕ) : ℝ) * launchSpeed (2*L) μ
      ∃ T σ₂ : ℝ, s ≤ T ∧ (B T)^2 = l ∧ B T = Real.sqrt l ∧
        (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M)
          let gap := v (1 / Real.sqrt l) - v 0
          (∀ t : ℝ, s ≤ t → t * (v (1 / B t) - v 0) = B t) ∧
          T * gap = Real.sqrt l ∧ k * gap ≤ large - small ∧
            large - small ≤ v 0 - small ∧ v 0 - small ≤ K * gap) ∧
        (∃ π : Measure (Surface L), Stationary μ π ∧ TimeStationary μ π ∧
          Integrable widthSq π ∧ bounds k K (saturated π) l) ∧
        bounds k K (l * (σ₂ + γ^2)) (l / T) ∧ bounds k K σ₂ (1 / T) ∧
        ScaleExperiments.{u} L α B T s k K σ₂

end TetrominoDeposition.Ring
