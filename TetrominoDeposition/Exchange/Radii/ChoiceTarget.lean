/-
Le Chen. The tests of the two originals: the set V, the discarded sets and the failures
of P:tt-many, with what the options, the meetings and the matching use of them. Statement
only. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.RadiiTarget
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Exchange.Radii.Systems
public import TetrominoDeposition.Exchange.Radii.Shell

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Graphical (Counts)

/-- The set V: in both copies a bulk cut with weight, outside the discarded set. No null set of
pairs is left out here, since `support` is asked at every point. -/
def undiscarded (F : Family Clock) (bad : ℕ → Ordered.Offers → Set (Cut × Clock)) (ρ : ℝ) (n : ℕ)
    (l : Bool → Ordered.Offers) : Set Pairs :=
  {z | ∀ k, cutAt z k ∈ bulk n (F.N n) ρ ∧ (cutAt z k, clockAt z k) ∉ bad n (l k) ∧
    0 < (F.sample n (l k)).weight (cutAt z k) (clockAt z k)}

/-- P:tt-many fails at the radius r in the original k. A system that is not admissible is no
failure, since the count is asked at every point of V. -/
def unmet (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (S : Scales) (D₀ ξ ξ' w r : ℝ) (k : Bool) : Set Pairs :=
  {z | (systemAt C A N B l z k).Admissible ∧
    ¬ (systemAt C A N B l z k).MeetsMany r (S.W r) (S.B r) D₀ ξ ξ' w}

/-- What X07 and X08 give at the size n, for every two allowed lists: the clauses `support` and
`Meetings`, the regularity of V, and at a point of V with admissible originals the tests of X10
and the visit to the windows. The constants D₀, ξ, w, ξ' are those of X10, h and τ come last. -/
structure Choice (F : Family Clock) (C : ℝ → ℤ → AxisZ → AxisZ) (μ : Measure Clock)
    (N : Clock → Counts) (B : Clock → Cell.Bits) (S : Scales) (v ρ b₀ D₀ ξ ξ' w D h τ Λ δ : ℝ)
    (bad : ℕ → Ordered.Offers → Set (Cut × Clock)) (n : ℕ) (l : Bool → Ordered.Offers) :
    Prop where
  regular : MeasurableSet (undiscarded F bad ρ n l)
  support : ∀ z, (Ordered.rearrange z).1 ∉ bad n (l false) →
    (Ordered.rearrange z).2 ∉ bad n (l true) →
    0 < Ordered.mass (Ordered.paired (F.experiment μ b₀ bad n (l false))
      (F.experiment μ b₀ bad n (l true))) z → z ∈ undiscarded F bad ρ n l
  meetings : ∀ x ∈ undiscarded F bad ρ n l, ∀ k,
    50 * Ordered.failures (fun i : Fin (Ordered.dyadicCount n ρ) =>
      unmet C (F.N n) N B l S D₀ ξ ξ' w (Variables.radius (level ρ n i)) k) x ≤
        Ordered.dyadicCount n ρ
  slack : ∀ i : Fin (Ordered.dyadicCount n ρ),
    5 * Real.log (2+n) ^ b₀ ≤ τ * S.B (Variables.radius (level ρ n i))
  original : ∀ x ∈ undiscarded F bad ρ n l, ∀ i : Fin (Ordered.dyadicCount n ρ), ∀ k,
    let s := systemAt C (F.N n) N B l x k
    let r := Variables.radius (level ρ n i)
    s.Admissible → x ∉ unmet C (F.N n) N B l S D₀ ξ ξ' w r k →
      Match.Original S r D₀ ξ ξ' w τ ((n : ℝ) ^ (6 : ℝ)) s
  visit : ∀ x ∈ undiscarded F bad ρ n l, ∀ i : Fin (Ordered.dyadicCount n ρ), ∀ k,
    let s := systemAt C (F.N n) N B l x k
    let r := Variables.radius (level ρ n i)
    s.Admissible →
      (∀ o ∈ sixOptions, Variables.LongPaths s.axis o v r (S.W r) (S.B r) 8 1 Λ δ (w/2)
        ((n : ℝ) ^ (6 : ℝ))) →
      (h*r ≤ s.cut.1 ∧ h*r ≤ s.rest) ∧
        (Match.windows S r D h w).Catches s (Real.log (2+n) ^ b₀)

/-- The premises are those of `RadiiSupply`. The discarded sets are chosen after ξ' and before
D, h, τ and the constants of the paths. -/
def ChoiceSupply : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (μ : Measure Clock) [IsProbabilityMeasure μ] (N : Clock → Counts)
      (B : Clock → Cell.Bits), Reads α μ N B →
      let h' := Cell.stored N B
      let f := Prod.map h' h'
      let Q := μ.map h'
      let v := Cell.velocity μ N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v →
        (∀ d e p : ℝ, 0 < d → d < e → e < p → Variables.Conclusion μ h' S (v 0) d e p) →
        Diameter.SmallInterval (Q.prod Q) S 2 1 (1/4) →
        Interior.Inside (Q.prod Q) S →
        Count.Estimate.{0} (μ.prod μ) f (Q.prod Q) S (v 0) →
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1/2 ∧
        ∀ (b b₀ ρ ζ g η : ℝ) (good : Set Clock), 0 < b → b < b₀ →
          0 < ρ → ρ ≤ ρ₀ → 0 < ζ → ζ ≤ ρ → 0 < η → η ≤ S.a → η ≤ 1 - 2*S.b →
          0 ≤ g → g ≤ η*ρ/16 → g ≤ η*ζ/8 → GoodSet μ N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          (∀ n l, (F.sample n l).Regular) → F.SizeTails μ → LogBounds F μ N B b →
          ∀ C : ℝ → ℤ → AxisZ → AxisZ, Translates C →
          ∀ D₀ : ℝ, 1 ≤ D₀ → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧
          ∀ w : ℝ, 0 < w → ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ ξ ∧
          ∃ bad : ℕ → Ordered.Offers → Set (Cut × Clock), F.Discarded μ ρ bad ∧
          ∀ D h τ Λ δ : ℝ, 0 < δ → 0 < h → h ≤ δ → h ≤ 1/16 → 0 < τ → 0 < Λ → 2*Λ < D →
            ∀ᶠ n : ℕ in atTop, ∀ l : Bool → Ordered.Offers,
              (∀ k, (l k).allowed n (F.W n) F.g) →
                Choice F C μ N B S (v 0) ρ b₀ D₀ ξ ξ' w D h τ Λ δ bad n l

end TetrominoDeposition.Exchange.Radii
