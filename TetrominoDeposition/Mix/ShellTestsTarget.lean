/-
Le Chen. Statement only: the tests on single shells at a dyadic radius,
joined from L:mix-shell (C8), L:mix-shells and the three consequences at a good radius (C9),
with constants common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutMatchTarget
public import TetrominoDeposition.Mix.RadiiTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (RecordZ Copies)
open Exchange.Match (Bounds)
open Shells.Variables (Band side span radius sampled indices)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The test of the shell I at the radius 2^j: the variable of the shell is at most the budget V_s
of L:mix-shells. It reads the two fields in the shell I only. -/
def shellTest (U : Band → ℕ → RecordZ × RecordZ → ℝ) (κ Z : ℝ) (I : Band) (j : ℕ) : Set Copies :=
  {z | U I j (ageRead X I z) ≤ shellAllowance κ Z (radius j) (span I)}

/-- All shells pass at the radius 2^j. -/
def shellsGood (U : Band → ℕ → RecordZ × RecordZ → ℝ) (κ Z : ℝ) (j : ℕ) : Set Copies :=
  {z | ∀ I, z ∈ shellTest X U κ Z I j}

/-- More than a fraction η of the dyadic radii in [n^ξ, n^e] fail. -/
def shellsMissed (U : Band → ℕ → RecordZ × RecordZ → ℝ) (κ Z ξ e η n : ℝ) : Set Copies :=
  {z | ¬ ∃ J₀ ⊆ indices ξ e n, (J₀.card : ℝ) ≤ η * (indices ξ e n).card ∧
    ∀ j ∈ indices ξ e n, j ∉ J₀ → z ∈ shellsGood X U κ Z j}

end OneDiagram

/-- **The shell tests of L:mix-exchange.** The first age t₀ comes first. For the range of radii, the
fraction η and the power J there are one tail F, one budget κ, Z, one set E of constants for the
path estimates and the first sizes, for all fractions and all cylinder factors D. The size n₁ may
depend on the triples Φ and on h. The variables U have four properties: those of L:mix-shell; few
radii fail; one shell seldom fails at a much larger radius; and at a radius where all shells pass,
both fields have the path estimates after every exchange up to that radius. "Almost every" is for
four independent samples of the clocks, as in L:mix-shell. -/
def UniformShellTests.{v} : Prop :=
  ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ ξ e P η J : ℝ, 0 < ξ → ξ < e → e < P → 0 < η → η < 1 → 0 < J →
    ∃ (F κ Z n₀ : ℝ) (E : Bounds) (n₁ : Finset (ℝ × ℝ × ℝ) → ℝ → ℝ),
      1 ≤ F ∧ 0 < κ ∧ 1 ≤ Z ∧ 2 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
        (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A → ∀ D : ℝ, 1 ≤ D →
          ∃ U : Band → ℕ → RecordZ × RecordZ → ℝ, ShellReaders X A t₀ D F U ∧
            (∀ n : ℝ, n₀ ≤ n → (copiesLaw X).real (shellsMissed X U κ Z ξ e η n) ≤ n ^ (-J)) ∧
            (∀ (I : Band) (i : ℕ), (copiesLaw X).real
              {z | ∃ j, radius i * span I ≤ radius j ∧ z ∉ shellTest X U κ Z I j} ≤
                F * Real.exp (-(Z * radius i ^ κ))) ∧
            ∀ᵐ w ∂(X.law.prod X.law).prod (X.law.prod X.law),
              let z := sampled (Cell.stored X.N X.B) w
              ∀ Φ : Finset (ℝ × ℝ × ℝ), (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) →
                ∀ h : ℝ, 0 < h → (∀ φ ∈ Φ, h ≤ E.δ φ.1 φ.2.1 φ.2.2) →
                  ∀ n : ℝ, n₁ Φ h ≤ n → ∀ j ∈ indices ξ e n, z ∈ shellsGood X U κ Z j →
                    ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i : Bool,
                      CutTested E Φ (cutUnits X (radius j) (A (radius j))) (rawSpeed X) h
                        (n ^ P / X.α) (n ^ P) (side i (ageAssign X A t₀ D L z))

/-- The shell tests from L:mix-shell (C8), the count and the good radius (C9). -/
def ShellTestsSupply.{v} : Prop :=
  UniformShell.{v} → UniformShellCount.{0} → UniformGoodRadius.{v} → UniformShellTests.{v}

end TetrominoDeposition.Mix
