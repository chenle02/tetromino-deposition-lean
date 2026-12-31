/-
Le Chen. Statements only: joining two prescribed sites, and the
incoming scores at many terminal sites, with the first time chosen before the sticky fraction.
Book, Chapter 14: L:power-prescribed with E:power-join and E:power-join-error, and
L:power-many with E:power-many.
-/
module

public import TetrominoDeposition.Mix.ScaleModel

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages Cell.Chord

universe v

/-- **Unit F3-A, statement only.** Steps 1 to 3 in the proof of L:power-prescribed after the
cut. The mean velocity between the two sites is at most r < 1, and the minimum is taken over
[-V,V]. The first time depends on r, V and q alone. -/
def UniformRun : Prop :=
  ∀ r V q : ℝ, 0 < r → r < 1 → 1 < V → 8 ≤ q → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      X.speed 0 ≤ (1-r)/2 * (V-1) →
      ∀ T : ℝ, T₀ ≤ T → ∀ s : ℝ, T^(42/100 : ℝ) ≤ s → s ≤ T^(801/1000 : ℝ) →
        ∀ x y : ℤ, |(x:ℝ)-y| ≤ r*s →
          let F := unjoined X 0 s x y
            (bestValue X.speed V s ((x:ℝ)-y) - T^(43/100 : ℝ))
          NullMeasurableSet F X.law ∧ X.law.real F ≤ T^(-10*q)

/-- **Unit F3-A, statement only.** L:power-prescribed. The constant C depends on b alone
and the first time on b and q, not on the fraction, the end a of the slopes, the multiplier K
or ζ. Since bestValue is s g(w) - wX - I(X), the event is the failure of E:power-join. -/
def UniformJoin : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℝ, 8 ≤ q → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T →
        ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
          H.K ∈ Usable X H a q →
          ∀ t s w e E : ℝ, 0 ≤ t →
            |w| < a → T^(-3/1000 : ℝ) ≤ edgeDist a w →
            T^(89/100 : ℝ) ≤ s → s ≤ 3*T →
            T^(44/100 : ℝ) ≤ e → e ≤ T^(51/100 : ℝ) →
            0 ≤ E → E ≤ T^(51/100 : ℝ) → E ≤ T^(5/1000 : ℝ)*e →
            ∀ x y : ℤ, tiltLoss X.speed a s ((x:ℝ)-y) w ≤ E →
              let F := unjoined X t s x y (bestValue X.speed a s ((x:ℝ)-y) - C*e)
              NullMeasurableSet F X.law ∧
                X.law.real F ≤
                  C*(C*(envelope H X.speed a w s e/e)*(1+E/e)^(H.τ+H.ε))^q + T^(-10*q)

/-- **Unit F3-A, statement only.** L:power-many. All sites of one deterministic interval of
length width a s w e are tested at once, over any deterministic time interval. -/
def UniformMany : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℝ, 8 ≤ q → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
      ∀ T : ℝ, T₀ ≤ T →
        ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
          H.K ∈ Usable X H a q →
          ∀ t s w e : ℝ, 0 ≤ t →
            |w| < a → T^(-3/1000 : ℝ) ≤ edgeDist a w →
            T^(96/100 : ℝ) ≤ s → s ≤ 2*T →
            T^(48/100 : ℝ) ≤ e → e ≤ T^(51/100 : ℝ) →
            ∀ x : ℝ,
              let F := {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc x (x + width X.speed a s w e) ∧
                s * X.speed w + C*e < X.score t s w z ω}
              NullMeasurableSet F X.law ∧
                X.law.real F ≤ (C*(envelope H X.speed a w s e/e))^q + T^(-5*q)

end TetrominoDeposition.Mix
