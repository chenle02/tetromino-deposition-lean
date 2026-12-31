/-
Le Chen. Truncation and the end intervals: the total mass of the cuts. X05, Book, Chapter 16.
Conditional on X01–X04, on the common site (X05 part two) and on the discarded tests.
-/
module

public import TetrominoDeposition.Ordered.FamilyTarget
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

/-- A cut o = (t,z). -/
abbrev Cut := ℝ × ℤ

/-- ν: α dt on (0,N) times counting measure in z. -/
def cuts (α N : ℝ) : Measure Cut :=
  (ENNReal.ofReal α • volume.restrict (Ioo 0 N)).prod Measure.count

/-- The random quantities of one experiment, at one size and one list. `counted D` holds the pairs
((i,x),ω) counted by Z_D. -/
structure Sample (Ω : Type*) where
  price : Cut → Ω → ℝ
  capped : ℝ → Cut → Ω → ℝ
  meeting : Cut → Ω → ℝ
  meets : Set Ω
  counted : ℝ → Set ((ℤ × ℤ) × Ω)
  reach : Ω → ℝ
  steps : Ω → ℝ

namespace Sample

variable {Ω : Type*} (s : Sample Ω)

/-- Λ_o = X_o + Y_o. -/
def weight (o : Cut) (ω : Ω) : ℝ := s.price o ω + s.meeting o ω

/-- ∫ Λ_o dν(o) over a set of cuts. -/
def mass (ν : Measure Cut) (A : Set Cut) (ω : Ω) : ENNReal :=
  ∫⁻ o in A, ENNReal.ofReal (s.weight o ω) ∂ν

/-- Z_D. -/
def count (D : ℝ) (ω : Ω) : ENNReal := Measure.count {q : ℤ × ℤ | (q,ω) ∈ s.counted D}

/-- X01, with the deterministic order of the truncations. -/
structure Regular [MeasurableSpace Ω] : Prop where
  price : Measurable (Function.uncurry s.price)
  capped : ∀ L, Measurable (Function.uncurry (s.capped L))
  meeting : Measurable (Function.uncurry s.meeting)
  meets : MeasurableSet s.meets
  counted : ∀ D, MeasurableSet (s.counted D)
  reach : Measurable s.reach
  steps : Measurable s.steps
  meeting_nonneg : ∀ o ω, 0 ≤ s.meeting o ω
  capped_nonneg : ∀ L o ω, 0 < L → 0 ≤ s.capped L o ω
  capped_le : ∀ L o ω, 0 < L → s.capped L o ω ≤ s.price o ω
  capped_cap : ∀ L o ω, 0 < L → s.capped L o ω ≤ 4 * L ^ 2
  sizes : ∀ ω, 0 ≤ s.reach ω ∧ 0 ≤ s.steps ω

end Sample

/-- The bulk of cuts. -/
def bulk (n N ρ : ℝ) : Set Cut :=
  {o | n ^ (1-ρ/8) ≤ o.1 ∧ o.1 ≤ N/2 ∧ |(o.2 : ℝ)| ≤ n ^ (4 : ℝ)}

/-- One clock space, with a sample for each size and list. The horizon is n^(1+ζ). -/
structure Family (Ω : Type*) where
  α : ℝ
  W : ℕ → ℝ
  ζ : ℝ
  g : ℝ
  sample : ℕ → Ordered.Offers → Sample Ω

namespace Family

variable {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω) (P : Measure Ω)

def N (n : ℕ) : ℝ := (n : ℝ) ^ (1+F.ζ)
def ν (n : ℕ) : Measure Cut := cuts F.α (F.N n)

/-- For all large n, uniformly in the allowed lists and offers. -/
def Uniformly (Q : ℕ → Sample Ω → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g → Q n (F.sample n l)

/-- X02, E:tt-meeting. -/
def MeetingIdentity : Prop := F.Uniformly fun n s =>
  ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂F.ν n ∂P = P s.meets

/-- X03, E:tt-count-tails. -/
def SizeTails : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ F.Uniformly fun n s =>
  ∀ y : ℝ, 0 ≤ y → P {ω | C * F.N n + y < s.reach ω + s.steps ω} ≤
    ENNReal.ofReal (C * Real.exp (-c*y))

/-- X03, E:tt-cuts, as p-th moments. -/
def CountMoments : Prop := ∀ D p ε : ℝ, 1 ≤ D → 1 ≤ p → 0 < ε →
  ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
    ∫⁻ ω, s.count D ω ^ p ∂P ≤ ENNReal.ofReal (C * (n : ℝ) ^ ε)

/-- X03, no counted encounter by n^(1-ε). -/
def EarlyCount (η : ℝ) : Prop := ∀ D ε J : ℝ, 1 ≤ D → 0 < ε → F.g ≤ η*ε/2 → 0 < J →
  ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
    P {ω | ∃ q : ℤ × ℤ, (q,ω) ∈ s.counted D ∧ (q.1 : ℝ) ≤ (n : ℝ) ^ (1-ε)} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-J))

/-- X04, E:tt-price-cap and the reachable site at a cut with weight, at almost every cut
and with no exceptional event. -/
def PriceCap : Prop := F.Uniformly fun n s => ∀ᵐ ω ∂P, ∀ᵐ o ∂F.ν n, 0 < s.weight o ω →
  s.price o ω ≤ 16 * (2 + s.steps ω) ^ 2 ∧ s.meeting o ω ≤ 2 ∧
    |(o.2 : ℝ)| ≤ s.reach ω + 1

/-- X04, P:tt-witness with E:tt-gradients: off a rare event the weight is at most a power of
the logarithm, its cut is counted and truncation has no effect. `b` is P_5 and R = log^b(2+n). -/
def Witness (b : ℝ) : Prop := ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D J : ℝ, D₀ ≤ D → 0 < J →
  ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
    let R := Real.log (2+n) ^ b
    P {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < s.weight o ω →
      s.price o ω ≤ 16 * (4+R) ^ 2 ∧ s.meeting o ω ≤ 2 ∧
      ((⌊o.1⌋,o.2),ω) ∈ s.counted D ∧
      ∀ L, 5*R+5 ≤ L → s.capped L o ω = s.price o ω} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-J))

/-- X05 part two, from P:tt-common (H13), the paths of P:tt-witness (X04) and the strict labels
(X01): except with a power probability no cut after N/2 has weight and the two rightmost
winners meet. The book has it in P:tt-time for g ≤ ηζ/8. -/
def CommonSite : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ F.Uniformly fun n s =>
  P {ω | ω ∉ s.meets ∨ ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → s.weight o ω = 0} ≤
    ENNReal.ofReal (C * (n : ℝ) ^ (-c))

/-- X06–X08. The discarded tests: one clock event of power probability and,
at almost every fixed cut of the bulk, an event of probability O(n^(-20)). -/
def Discarded (ρ : ℝ) (bad : ℕ → Ordered.Offers → Set (Cut × Ω)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g → MeasurableSet (bad n l) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-c)) ∧
        ∀ᵐ o ∂(F.ν n).restrict (bulk n (F.N n) ρ),
          P {ω | (o,ω) ∈ bad n l ∧ ω ∉ E} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-20 : ℝ))

/-- P:tt-time, with p-th moments in place of p-norms. -/
structure Times (b₀ η : ℝ) : Prop where
  total : ∀ p ε : ℝ, 1 ≤ p → 0 < ε → ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
    ∫⁻ ω, s.mass (F.ν n) univ ω ^ p ∂P ≤ ENNReal.ofReal (C * (n : ℝ) ^ ε)
  early : ∀ p ε J : ℝ, 1 ≤ p → 0 < ε → F.g ≤ η*ε/2 → 0 < J →
    ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) {o | o.1 ≤ (n : ℝ) ^ (1-ε)} ω ^ p ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-J))
  truncate : ∀ p J : ℝ, 1 ≤ p → 0 < J → ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
    ∀ L, Real.log (2+n) ^ b₀ ≤ L →
      ∫⁻ ω, (∫⁻ o, ENNReal.ofReal (s.price o ω - s.capped L o ω) ∂F.ν n) ^ p ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-J))
  late : ∃ δ : ℝ, 0 < δ ∧ (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) {o | F.N n / 2 ≤ o.1} ω ^ p ∂P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-δ))) ∧
    ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      let y := ∫ o, ∫ ω, s.meeting o ω ∂P ∂F.ν n
      1 - C * (n : ℝ) ^ (-δ) ≤ y ∧ y ≤ 1

/-- Total cut mass of the bulk and its normalized law. -/
def volume (ρ : ℝ) (n : ℕ) : ℝ := (F.ν n).real (bulk n (F.N n) ρ)
def bulkLaw (ρ : ℝ) (n : ℕ) : Measure Cut :=
  (F.ν n (bulk n (F.N n) ρ))⁻¹ • (F.ν n).restrict (bulk n (F.N n) ρ)

/-- One copy in the six interfaces: X^L and Y on the bulk at L = log^b₀(2+n),
with the untruncated totals over all cuts. -/
def experiment (b₀ : ℝ) (bad : ℕ → Ordered.Offers → Set (Cut × Ω)) (n : ℕ)
    (l : Ordered.Offers) : Ordered.Experiment (Cut × Ω) where
  x := fun z => (F.sample n l).capped (Real.log (2+n) ^ b₀) z.1 z.2
  y := fun z => (F.sample n l).meeting z.1 z.2
  bad := bad n l
  fullX := ∫ o, ∫ ω, (F.sample n l).price o ω ∂P ∂F.ν n
  fullY := ∫ o, ∫ ω, (F.sample n l).meeting o ω ∂P ∂F.ν n

/-- The one-copy inputs with the estimates, except the shell frequency. One choice of c, M, S, D,
R serves every list at size n. -/
def OneCopy (ρ b₀ : ℝ) (bad : ℕ → Ordered.Offers → Set (Cut × Ω)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, 0 < β → ∃ K B : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    IsProbabilityMeasure (F.bulkLaw ρ n) ∧ ∃ M S D R : ℝ,
      Ordered.Estimates n a β K B 0 (F.volume ρ n) M S D R ∧
      ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
        let Q := (F.bulkLaw ρ n).prod P
        let e := F.experiment P b₀ bad n l
        ∃ u : ℝ, Ordered.TimeInput e Q (F.volume ρ n) M S R u ∧
          Ordered.OutsideInput e Q (F.volume ρ n) R u ∧
          Ordered.DiscardInput e Q (F.volume ρ n) D

/-- The bounds on the full integrals used by G02, on a table. The body is
FlatSide.FullMass of FlatMixedTarget.lean at F.W, F.ζ and F.g. -/
def FullMass (I : Ordered.Table) (ρ : ℝ) : Prop :=
  (∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      let z := I n ((n : ℝ) ^ (1+F.ζ)) ρ l
      0 ≤ z.x ∧ z.x ≤ C * (n : ℝ) ^ ξ) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
      let z := I n ((n : ℝ) ^ (1+F.ζ)) ρ l
      |1 - z.y| ≤ C * (n : ℝ) ^ (-c)

/-- X01. The table holds the integrals of this family. -/
def Tabulates (I : Ordered.Table) (ρ b₀ : ℝ) (bad : ℕ → Ordered.Offers → Set (Cut × Ω)) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
    I n ((n : ℝ) ^ (1+F.ζ)) ρ l =
      Ordered.totals ((F.bulkLaw ρ n).prod P) (F.volume ρ n) (F.experiment P b₀ bad n l)

end Family

/-- X05. Every power b₀ above the power b of the gradients is allowed, so
later steps can still enlarge it. The two bounds on g are those of E:tt-lists
and are the ones on which the suppliers of the counts rely. -/
def TimesSupply.{u} : Prop :=
  ∀ b b₀ : ℝ, 0 < b → b < b₀ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Family Ω) (η : ℝ),
    0 < F.α → F.α ≤ 1 → 0 < F.ζ → F.ζ < 1/2 → 0 < η →
    0 ≤ F.g → F.g ≤ η/4 →
    (∀ n l, (F.sample n l).Regular) →
    F.MeetingIdentity P → F.SizeTails P → F.CountMoments P → F.EarlyCount P η →
    F.PriceCap P → F.Witness P b → F.CommonSite P →
    F.Times P b₀ η ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → F.g ≤ η*ρ/16 →
      ∀ bad : ℕ → Ordered.Offers → Set (Cut × Ω), F.Discarded P ρ bad →
        F.OneCopy P ρ b₀ bad ∧
        ∀ I : Ordered.Table, F.Tabulates P I ρ b₀ bad → F.FullMass I ρ

end TetrominoDeposition.Exchange
