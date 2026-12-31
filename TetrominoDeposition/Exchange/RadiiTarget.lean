/-
Le Chen. Statement. The physical family on the clock space has a realization of the six
interfaces at the radii of E:tt-bulk. Book, Chapter 16 (P:tt-weights, P:tt-exchange).
-/
module

public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Exchange.UniformTarget
public import TetrominoDeposition.Exchange.WindowsTarget
public import TetrominoDeposition.Shells.Variables.Target

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells
open Cell (AxisZ)
open Graphical (Counts)
open Shells.Variables (Scales)

/-- Counts and bits on the clock space, read from the backward half of the axis.
The law of the axis is that of two independent halves of these clocks. -/
structure Reads (α : unitInterval) (μ : Measure Clock) (N : Clock → Counts)
    (B : Clock → Cell.Bits) : Prop where
  clocks : MarkedClocks α μ N B
  law : μ.map Subtype.val = (μ.map (Cell.stored N B)).prod (μ.map (Cell.stored N B))
  half : ∀ᵐ X ∂μ, X.1.2 = Cell.stored N B X

/-- The two bounds of X04 that X07 and X08 take, at every power of n. -/
def LogBounds (F : Family Clock) (μ : Measure Clock) (N : Clock → Counts)
    (B : Clock → Cell.Bits) (b : ℝ) : Prop :=
  (∀ C J : ℝ, 1 ≤ C → 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    μ {ω | ¬ GradientsAt (N ω) (B ω) (F.N n) C (Real.log (2+n) ^ b)} ≤
      ENNReal.ofReal (K * (n : ℝ) ^ (-J))) ∧
  ∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      μ {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
        PathsAt (N ω) (B ω) (F.N n) l o (5 * Real.log (2+n) ^ b + 5)} ≤
        ENNReal.ofReal (K * (n : ℝ) ^ (-J))

/-- X11. The premises are those of X07, X08 and X10 at the clock space, and the
simultaneous shell estimates. The bound ρ₀ comes first, as in X07. -/
def RadiiSupply : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (μ : Measure Clock) [IsProbabilityMeasure μ] (N : Clock → Counts)
      (B : Clock → Cell.Bits), Reads α μ N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let Q := μ.map h
      let v := Cell.velocity μ N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v →
        (∀ d e p : ℝ, 0 < d → d < e → e < p → Variables.Conclusion μ h S (v 0) d e p) →
        Diameter.SmallInterval (Q.prod Q) S 2 1 (1/4) →
        Interior.Inside (Q.prod Q) S →
        Count.Estimate.{0} (μ.prod μ) f (Q.prod Q) S (v 0) →
        Lines.Prescribed (Q.prod Q) S (v 0) →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1/2 ∧
        ∀ (b b₀ ρ ζ g η : ℝ) (good : Set Clock), 0 < b → b < b₀ →
          0 < ρ → ρ ≤ ρ₀ → 0 < ζ → ζ ≤ ρ → 0 < η → η ≤ S.a → η ≤ 1 - 2*S.b →
          0 ≤ g → g ≤ η*ρ/16 → g ≤ η*ζ/8 → GoodSet μ N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          (∀ n l, (F.sample n l).Regular) → F.SizeTails μ → LogBounds F μ N B b →
            F.Radii.{0,0,0,0} μ ρ b₀

/-- A clock space of this kind exists at every positive fraction. -/
def ReadsSupply : Prop :=
  ∀ (α : unitInterval), 0 < α → ∃ (μ : Measure Clock) (_ : IsProbabilityMeasure μ)
    (N : Clock → Counts) (B : Clock → Cell.Bits), Reads α μ N B

end TetrominoDeposition.Exchange
