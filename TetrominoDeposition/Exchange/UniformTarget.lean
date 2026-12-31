/-
Le Chen. Statement. The exchange of the weights on the table of one physical family, from
the bounds of X05 and the meeting tests at many radii. Book, Chapter 16 (P:tt-weights,
P:tt-exchange).
-/
module

public import TetrominoDeposition.Exchange.TimesTarget
public import TetrominoDeposition.Ordered.FamilyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Exchange

/-- What X11 has to supply for one pair of experiments: tests T and patches p
at the m radii, on two independent copies. These are the seven clauses of
Ordered.Supplied that X05 does not give. -/
structure Realized {O X F A Y : Type*} [MeasurableSpace O] [MeasurableSpace X]
    [MeasurableSpace F] [MeasurableSpace A] {m : ℕ}
    (τ : Measure O) (Q : Measure X) (ν : Measure F) (κ : Measure A)
    (e e' : Ordered.Experiment (O × X)) (T : Ordered.Tests (Ordered.Joint O X) m)
    (p : Fin m → Ordered.Patch (Ordered.Joint O X) F A Y) (b : ℕ) (C q ε η : ℝ) : Prop where
  support : ∀ z, (Ordered.rearrange z).1 ∉ e.bad → (Ordered.rearrange z).2 ∉ e'.bad →
    0 < Ordered.mass (Ordered.paired e e') z → z ∈ T.V
  locality : Ordered.Locality (τ.prod τ) (Q.prod Q) ν κ (Ordered.paired e e') T p b q
  shells : Ordered.Shells (τ.prod τ) (Q.prod Q) T p b C q ε η
  windows : ∀ i, (p i).Windows (Ordered.jointLaw τ Q) (Ordered.paired e e')
  options : Ordered.Options T p
  meetings : Ordered.Meetings T
  matching : Ordered.Matching (τ.prod τ) (Q.prod Q) ν κ T p C q ε

namespace Family

variable {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω) (P : Measure Ω)

/-- X11, with X06–X10 below it. For every tolerance ε there are constants and
discarded sets, and for all large n every two allowed lists have a realization
at the radii of E:tt-bulk. The discarded sets may depend on ε, and the shell
frequency η on the two lists. -/
def Radii.{s,t,y} (ρ b₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ (C q K : ℝ) (b : ℕ) (bad : ℕ → Ordered.Offers → Set (Cut × Ω)),
    0 < C ∧ 0 < q ∧ 0 < K ∧ 0 < b ∧ F.Discarded P ρ bad ∧
    ∀ᶠ n : ℕ in atTop, ∀ l h : Ordered.Offers,
      l.allowed n (F.W n) F.g → h.allowed n (F.W n) F.g →
      ∃ η : ℝ, 0 ≤ η ∧ η ≤ K * (n : ℝ) ^ (-20 : ℝ) ∧
      ∃ (G : Type s) (A : Type t) (Y : Type y) (_ : MeasurableSpace G) (_ : MeasurableSpace A)
        (ν : Measure G) (κ : Measure A) (_ : IsProbabilityMeasure ν) (_ : IsProbabilityMeasure κ)
        (T : Ordered.Tests (Ordered.Joint Cut Ω) (Ordered.dyadicCount n ρ))
        (p : Fin (Ordered.dyadicCount n ρ) → Ordered.Patch (Ordered.Joint Cut Ω) G A Y),
        Realized (F.bulkLaw ρ n) P ν κ (F.experiment P b₀ bad n l) (F.experiment P b₀ bad n h)
          T p b C q ε η

end Family

/-- X12. The premises up to CommonSite are those of TimesSupply, in the same
order. The table is any table that holds the integrals of the family, so the
one of X01 serves here, in FullMass and in the price identity. The empty
discarded set in Tabulates is no restriction, since the totals do not use it. -/
def UniformExchangeSupply.{u,s,t,y} : Prop :=
  ∀ b b₀ : ℝ, 0 < b → b < b₀ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Family Ω) (η : ℝ),
    0 < F.α → F.α ≤ 1 → 0 < F.ζ → F.ζ < 1/2 → 0 < η →
    0 ≤ F.g → F.g ≤ η/4 →
    (∀ n l, (F.sample n l).Regular) →
    F.MeetingIdentity P → F.SizeTails P → F.CountMoments P → F.EarlyCount P η →
    F.PriceCap P → F.Witness P b → F.CommonSite P →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1/2 → F.g ≤ η*ρ/16 → F.Radii.{u,s,t,y} P ρ b₀ →
      ∀ I : Ordered.Table, F.Tabulates P I ρ b₀ (fun _ _ => ∅) →
        Ordered.UniformExchange F.W I ρ F.ζ F.g

end TetrominoDeposition.Exchange
