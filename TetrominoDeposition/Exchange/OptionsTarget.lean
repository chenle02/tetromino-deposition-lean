/-
Le Chen. First statement. Ordinary paths and the six options at a cut with weight. Book,
Chapter 16 (L:tt-options), with the scales. Statement only.
-/
module

public import TetrominoDeposition.Exchange.WindowsDefs
public import TetrominoDeposition.Exchange.WitnessTarget
public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.Diameter.Bounds

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Graphical (Counts)
open Shells
open Shells.Variables (Scales)

namespace System

variable (s : System)

/-- Part 2 at the cut. No option score exceeds the ordinary maximum of its
class by more than e, and every option path of slack at most 5L is within w
of the cut on all layers there. -/
def NearCut (L e w : ℝ) : Prop :=
  ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    c + p.reward ≤ s.best J + e ∧
    (s.best J - 5*L ≤ c + p.reward → ∀ a, p.On o a → time a = 0 → |(p.site a : ℝ)| ≤ w)

/-- The option paths of slack at most 5L stay within K on all layers up to
time distance T from the cut, and are within w on all layers at distance u. -/
def Stays (L T K u w : ℝ) : Prop :=
  ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    s.best J - 5*L ≤ c + p.reward → ∀ a, p.On o a →
      (|time a| ≤ T → |(p.site a : ℝ)| ≤ K) ∧ (|time a| = u → |(p.site a : ℝ)| ≤ w)

end System

/-- L:tt-options, from the contenders of P:tt-diameter part 1 at κ₀ = 1/4 (H13),
the tails of X03, and the gradients and paths of X04 with their power b. The
bound ρ₀ comes before every other parameter, and the power b₀ > b of L is free.
One event `E n l` of the clocks is discarded, and one measurable set `Z n l` of
pairs that is null at almost every cut off `E n l`. Outside both, every bulk cut
with weight has the two witnesses at slack L and the bounds of part 2, with one
power as the error at all radii. At each radius where the path estimate
`LongPaths` of P:tt-shells holds at the cut, the option paths stay in its
range Λ on [-8r,8r] and are within w₀ at -hr and hr. The range Λ is given by
that estimate, before w₀ and h. -/
def OptionsSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let Q := P.map (Cell.stored N B)
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Diameter.SmallInterval (Q.prod Q) S 2 1 (1/4) →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1/2 ∧
        ∀ (b b₀ ρ ζ g η : ℝ) (good : Set Ω), 0 < b → b < b₀ →
          0 < ρ → ρ ≤ ρ₀ → 0 < ζ → ζ ≤ ρ → 0 < η → η ≤ S.a → η ≤ 1 - 2*S.b →
          0 ≤ g → g ≤ η*ρ/16 → g ≤ η*ζ/8 → GoodSet P N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          let R := fun n : ℕ => Real.log (2+n) ^ b
          let L := fun n : ℕ => Real.log (2+n) ^ b₀
          let sys := fun (n : ℕ) (l : Ordered.Offers) (o : Cut) (ω : Ω) (X : Cell.AxisZ) =>
            (⟨N ω, B ω, F.N n, l, o, X⟩ : System)
          F.SizeTails P →
          (∀ C J : ℝ, 1 ≤ C → 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
            P {ω | ¬ GradientsAt (N ω) (B ω) (F.N n) C (R n)} ≤
              ENNReal.ofReal (K * (n : ℝ) ^ (-J))) →
          (∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
            ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
              P {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
                PathsAt (N ω) (B ω) (F.N n) l o (5 * R n + 5)} ≤
                ENNReal.ofReal (K * (n : ℝ) ^ (-J))) →
          ∃ (c C : ℝ) (E : ℕ → Ordered.Offers → Set Ω)
            (Z : ℕ → Ordered.Offers → Set (Cut × Ω)), 0 < c ∧ 0 < C ∧
            (∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
              MeasurableSet (E n l) ∧ P (E n l) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-c)) ∧
              MeasurableSet (Z n l) ∧ (∀ᵐ o ∂(F.ν n).restrict (bulk n (F.N n) ρ),
                P {ω | (o,ω) ∈ Z n l ∧ ω ∉ E n l} = 0) ∧
              ∀ ω ∉ E n l, ∀ o ∈ bulk n (F.N n) ρ, (o,ω) ∉ Z n l →
                0 < (F.sample n l).weight o ω →
                  PathsAt (N ω) (B ω) (F.N n) l o (L n) ∧
                  ∀ X, (sys n l o ω X).Admissible →
                    (sys n l o ω X).NearCut (L n) (1 + 2 * R n)
                      ((n : ℝ) ^ (-c) * S.W ((n : ℝ) ^ (1-ρ/2)))) ∧
            ∀ T K Λ δ w₀ : ℝ, 8 ≤ T → 0 < K → 0 < δ → 0 < w₀ →
              ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
                ∀ ω ∉ E n l, ∀ o ∈ bulk n (F.N n) ρ, (o,ω) ∉ Z n l →
                  0 < (F.sample n l).weight o ω →
                    ∀ X, (sys n l o ω X).Admissible →
                      ∀ j ∈ Variables.indices (1-ρ/2) (1-ρ/4) n,
                        let r := Variables.radius j
                        (∀ o' ∈ sixOptions, Variables.LongPaths X o' (v 0) r (S.W r) (S.B r)
                          T K Λ δ (w₀/2) ((n : ℝ) ^ (6 : ℝ))) →
                        ∀ h : ℝ, 0 < h → h ≤ δ → h ≤ 8 →
                          (sys n l o ω X).Stays (L n) (8*r) (Λ * S.W r) (h*r) (w₀ * S.W r)

end TetrominoDeposition.Exchange
