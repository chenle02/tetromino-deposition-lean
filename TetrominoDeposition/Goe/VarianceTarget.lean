/- Le Chen. C:goe-variance in conditional form, statement only: if the flat height converges in law
on the scale of T:goe-flat, its variance converges. The limit law is a variable. The convergence in
law is a hypothesis here, proved in Goe/FlatLawClosure.lean. Book, Chapter 1. -/
module

public import TetrominoDeposition.Goe.ConstantsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The scale σ = (Λ D² / 2)^(1/3) of the book. -/
def flatScale (D : ℝ≥0) (Λ : ℝ) : ℝ := (Λ * (D : ℝ) ^ 2 / 2) ^ (1 / 3 : ℝ)

/-- The display of T:goe-flat with a law ρ in the place of the law of X_GOE: as t → ∞ through
the reals, (H_t(0) - v t) / (σ t^(1/3)) converges in law to 4^(-1/3) X, where X has law ρ. -/
def FlatConvergence (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → ℤ → ℝ≥0 → ℕ)
    (v₀ : ℝ) (D : ℝ≥0) (Λ : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Prop :=
  TendstoInDistribution
    (fun (t : ℝ≥0) ω => ((H ω 0 t : ℝ) - v₀ * (t : ℝ)) / (flatScale D Λ * (t : ℝ) ^ (1 / 3 : ℝ)))
    atTop (fun x : ℝ => (4 : ℝ) ^ (-(1 / 3) : ℝ) * x) (fun _ => P) ρ

/-- **C:goe-variance, conditional form.** At a positive fraction let v be the speed and let
D and Λ be the constants of the book. If the flat height converges as in T:goe-flat, with any
law ρ in the place of the law of X_GOE, then ρ has a finite and positive variance, and
t^(-2/3) Var H_t(0) converges to σ² 4^(-2/3) Var ρ = (Λ D² / 8)^(2/3) Var ρ. -/
def FlatVarianceTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{u} α v → StepVarianceAt.{u} α D → ResponseAt.{u} α D Λ →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H →
    ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], FlatConvergence P H (v 0) D Λ ρ →
      let L := (Λ * (D : ℝ) ^ 2 / 8) ^ (2 / 3 : ℝ) * variance id ρ
      MemLp id 2 ρ ∧ (∀ t : ℝ≥0, MemLp (fun ω => (H ω 0 t : ℝ)) 2 P) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ (-(2 / 3) : ℝ) * variance (fun ω => (H ω 0 t : ℝ)) P)
        atTop (𝓝 L) ∧
      L = flatScale D Λ ^ 2 * (4 : ℝ) ^ (-(2 / 3) : ℝ) * variance id ρ ∧ 0 < L

end TetrominoDeposition.Goe
