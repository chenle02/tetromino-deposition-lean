/-
Le Chen. Statement only: L:mix-a49 (E:mix-61) with the exponent k m of
the cost in place of k², where m is the exponent of E:mix-54. It replaces
`UniformNestedPaths`, which allows every k ≥ 1 and does not have the condition k ≥ m of the
book (j = max(p, m, 1), Chapter 19). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiiTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Shells

/-- **L:mix-a49**, E:mix-61, for every exponent k ≥ 1 of the shell bounds. Along the intervals from
the whole path down to [a,b], of length T, the displacement stays below B V_T^k A_T² and the cost
below B V_T^(k m) A_T in absolute value, if the first bound holds with the factor K for the whole
path. The number m comes first and depends on nothing, and B = M (1+K)^g is a polynomial in K. -/
def UniformNestedPowers.{v} : Prop :=
  ∃ (ε₀ t₁ : ℝ) (m : ℕ), 0 < ε₀ ∧ ε₀ < 1 / 4 ∧ 1 ≤ t₁ ∧ 1 ≤ m ∧
    ∀ (t₀ ε rs C G : ℝ) (k : ℕ), 1 ≤ t₀ → 0 < ε → ε ≤ ε₀ →
    t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → 1 ≤ G → 1 ≤ k → ∀ ξ P : ℝ, 0 < ξ → ξ < P →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ W : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ W → ∃ (M : ℝ) (g : ℕ), 1 ≤ M ∧
        ∀ Z E K : ℝ, 1 ≤ Z → 1 ≤ E → 1 ≤ K → ∃ n₀ : ℝ, 2 ≤ n₀ ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
            let qs := A rs ^ 2 / rs
            ∀ lam : ℝ, Supports X qs lam → ∀ (Y : AxisZ) (n r : ℝ), n₀ ≤ n → n ^ ξ ≤ r →
              r ≤ n ^ P → GoodField X A t₀ qs lam ε C G k κ Z r Y →
                ∀ (plain : Bool) (o : ZeroOption) (p : History) (a b : Layer),
                  NearLeast X A r K (n ^ E) plain o Y p a b →
                    let T₀ := ageBetween X p.first p.last
                    let T := ageBetween X a b
                    T₀ ≤ W * n ^ P → n ^ (ξ / 2) ≤ T → InWindow X W T r a b →
                    |(p.finish:ℝ) - p.start| ≤ K * shellAllowance κ Z r T₀ ^ k * A T₀ ^ 2 →
                      let B := M * (1 + K) ^ g
                      let V := shellAllowance κ Z r T
                      |(p.site b:ℝ) - p.site a| ≤ B * V ^ k * A T ^ 2 ∧
                        |historyCost X (p.restrict a b)| ≤ B * V ^ (k * m) * A T

/-- L:mix-a49 from L:mix-nesting, the ratios and L:mix-ordinary (E:mix-54). -/
def NestedPowerSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformSupportLines.{v} → UniformNesting.{v} →
    UniformNestedPowers.{v}

/-- The three consequences at a good radius, from the same inputs. The conclusion is the
`UniformGoodRadius`, which the later units read. -/
def GoodRadiusSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformSupportLines.{v} → UniformNesting.{v} →
    UniformGoodRadius.{v}

end TetrominoDeposition.Mix
