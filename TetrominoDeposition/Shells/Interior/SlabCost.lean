/-
Le Chen. Ordinary displacement estimates over a full slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Own

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Variables (Scales Shape)

def allowance (S : Scales) (T y u h : ℝ) (i j : ℤ) : ℝ :=
  u + Real.log (2 + T / max 1 h) +
    Real.log (2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.errW T)

/-- Both estimates of P:tt-cost on the original slab. Only the
upper estimate requires a cone and a lower bound on the duration. -/
def CostComparison (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d →
    ∀ i j : ℤ,
      let h := time d - time c
      let z := (j:ℝ) - i
      let A := allowance S T y u h i j
      (∀ p, Endpoints X none c d i j p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ p.cost v) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
        p.cost v ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

def Costs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, ε ∈ Ioo (0:ℝ) (1/4) →
    ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S v B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ T : ℝ, S.t₀ ≤ T → ∀ a : ℝ, ∀ y : ℤ, ∀ u : ℝ, 1 ≤ u →
        P.real {ω | ¬ CostComparison S (v 0) F ε C k a T y u (f ω)} ≤ C * Real.exp (-u)

end TetrominoDeposition.Shells.Interior
