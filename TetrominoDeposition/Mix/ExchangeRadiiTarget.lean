/-
Le Chen. First statement: L:mix-exchange. At the dyadic radii of the
bulk, two experiments in sticky units have exchanges that succeed with a fixed chance and keep
all tests at larger radii, with constants common to all fractions 0 < α ≤ 1. Statement only.
Book, Chapter 19 (the bulk).
-/
module

public import TetrominoDeposition.Mix.NearCutsTarget
public import TetrominoDeposition.Mix.WeightsTarget
public import TetrominoDeposition.Exchange.RadiiTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The bulk of cuts for the horizon n^(1+ζ): the sticky time t lies between n^(1-ρ/8) and half the
horizon, and the site within n^4 of zero. The first coordinate of a cut is the physical time t/α. -/
def exchangeBulk (ζ ρ : ℝ) (n : ℕ) : Set Cut :=
  {o | (X.α * o.1, o.2) ∈ bulk n ((n:ℝ) ^ (1+ζ)) ρ}

/-- The mass of the bulk for dt times counting measure, with t the sticky time. -/
def stickyVolume (ζ ρ : ℝ) (n : ℕ) : ℝ :=
  (cuts X.α (stickyHor X ζ n)).real (exchangeBulk X ζ ρ n)

/-- That measure on the bulk, normalized. -/
def stickyBulkLaw (ζ ρ : ℝ) (n : ℕ) : Measure Cut :=
  (cuts X.α (stickyHor X ζ n) (exchangeBulk X ζ ρ n))⁻¹ •
    (cuts X.α (stickyHor X ζ n)).restrict (exchangeBulk X ζ ρ n)

/-- One experiment in sticky units, for the list l: the price α X^L, truncated at the sticky slack
L = log^4(2+n), and the meeting weight, with the full totals over all cuts. A slack counts launches,
so its cap is L / d. -/
def stickyExperiment (ζ : ℝ) (good : Set S) (bad : Set (Cut × S)) (n : ℕ) (l : Ordered.Offers) :
    Ordered.Experiment (Cut × S) :=
  let s := (stickyFamily X (stickyHor X ζ) good).sample n l
  { x := fun z => X.α * s.capped (Real.log (2+n) ^ 4 / X.d) z.1 z.2
    y := fun z => s.meeting z.1 z.2
    bad := bad
    fullX := priceTotal X (stickyHor X ζ) good n l
    fullY := meetTotal X (stickyHor X ζ) good n l }

/-- A set that may be discarded: off one event of probability at most K n^(-c), its probability at
almost every cut of the bulk is at most K n^(-20). -/
def SmallBad (ζ ρ K c : ℝ) (n : ℕ) (bad : Set (Cut × S)) : Prop :=
  MeasurableSet bad ∧ ∃ E : Set S, MeasurableSet E ∧ X.law.real E ≤ K * (n:ℝ) ^ (-c) ∧
    ∀ᵐ o ∂stickyBulkLaw X ζ ρ n,
      X.law.real {ω | (o, ω) ∈ bad ∧ ω ∉ E} ≤ K * (n:ℝ) ^ (-20 : ℝ)

end OneDiagram

/-- The gap exponent of the book: η min(ρ/16, ζ/8) with η = min(a, μ), from E:mix-43. -/
def exchangeGap (a b ζ ρ : ℝ) : ℝ := gapPower a b * min (ρ / 16) (ζ / 8)

/-- **L:mix-exchange.** The bound ρ₀ comes after the exponents of E:mix-43. In the book it is set
by the diameter exponent of L:mix-a52. For each ρ ≤ ρ₀, ζ ≤ ρ and each tolerance ε there are one
density bound C, one chance q of success, one separation j of the radii, one pair K, c for the
discarded sets and one first size n₀, for all fractions. Then for every size n ≥ n₀ there are
discarded sets, and every two allowed lists have the tests and the exchanges at the dyadic radii
between n^(1-ρ/2) and n^(1-ρ/4). `Exchange.Realized` lists what these satisfy. It is a statement on
two independent samples and the cuts, and contains no fraction.

An exchange changes the launches, so the clocks are the coordinates of the space, as in the unit
X11 for one fraction (`Exchange.Reads`). L:mix-a76 is carried from there to every space by the law
of the clocks. -/
def UniformRadii : Prop :=
  ∀ a b R t₀ : ℝ, PowerRatioWith.{0} a b R t₀ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1/2 ∧
    ∀ ρ ζ ε : ℝ, 0 < ζ → ζ ≤ ρ → ρ ≤ ρ₀ → 0 < ε → ε < 1 →
      ∃ (C q K c : ℝ) (j n₀ : ℕ), 0 < C ∧ 0 < q ∧ 0 < K ∧ 0 < c ∧ 0 < j ∧ 1 ≤ n₀ ∧
        ∀ X : Diagram Clock, Reads X.α X.law X.N X.B →
          ∀ good : Set Clock, GoodSetP X.law X.N X.B (stickyHor X ζ) good →
          ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
            ∃ bad : Ordered.Offers → Set (Cut × Clock),
              (∀ l : Ordered.Offers, l.allowed n (A ^ 2) (exchangeGap a b ζ ρ) →
                SmallBad X ζ ρ K c n (bad l)) ∧
              ∀ l h : Ordered.Offers, l.allowed n (A ^ 2) (exchangeGap a b ζ ρ) →
                h.allowed n (A ^ 2) (exchangeGap a b ζ ρ) →
                ∃ η : ℝ, 0 ≤ η ∧ η ≤ K * (n:ℝ) ^ (-20 : ℝ) ∧
                ∃ (G V Y : Type) (_ : MeasurableSpace G) (_ : MeasurableSpace V)
                  (ν : Measure G) (κ : Measure V) (_ : IsProbabilityMeasure ν)
                  (_ : IsProbabilityMeasure κ)
                  (T : Ordered.Tests (Ordered.Joint Cut Clock) (Ordered.dyadicCount n ρ))
                  (p : Fin (Ordered.dyadicCount n ρ) →
                    Ordered.Patch (Ordered.Joint Cut Clock) G V Y),
                  Realized (stickyBulkLaw X ζ ρ n) X.law ν κ
                    (stickyExperiment X ζ good (bad l) n l)
                    (stickyExperiment X ζ good (bad h) n h) T p j C q ε η

end TetrominoDeposition.Mix
