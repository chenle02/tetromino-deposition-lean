/-
Le Chen. T:sh-order, I4. Preliminary scales of the upright bar, P:sh-bar-contact: parts
S1 to S3 of P:sh-scales with move reward 3/4. Book, Chapter 20, proof for the parts. Statement
only.
-/
module

public import TetrominoDeposition.Sh.UprightSmallTiltsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Scale

open Graphical Speed

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- g is the speed and L the mean absolute deviation of the flat score, on every clock space. -/
def Common (g : ℝ → ℝ) (L : Time → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    Growth.speed P N = g ∧ ∀ t : Time, Growth.mad P N t 0 = L t

/-- B(T) = sup over 1 ≤ r ≤ T of (1+L_r)(T/r)^(1/8), and h(T) is the largest h in [0,h₀] with
T κ(h) ≤ B(T), for real ages T ≥ 1. -/
def Envelope (g : ℝ → ℝ) (L B h : Time → ℝ) (h₀ : ℝ) : Prop :=
  ∀ T : Time, 1 ≤ T →
    1 ≤ B T ∧ 0 < h T ∧
    IsLUB ((fun r : Time => (1 + L r) * ((T : ℝ) / r) ^ (1 / 8 : ℝ)) '' Icc 1 T) (B T) ∧
    IsGreatest {b : ℝ | b ∈ Icc 0 h₀ ∧ (T : ℝ) * (g b - g 0) ≤ B T} (h T)

/-- The preliminary width B/h. -/
def reach (B h : Time → ℝ) (T : Time) : ℝ := B T / h T

/-- For some p ≤ T, some y in J and some x, Q_p(x,y) - p v + (l/2)|x-y| exceeds z b. All durations
end at T. Only finite passages count. -/
def Excess (n : Counts) (T : Time) (J : Set ℤ) (v b l z : ℝ) : Prop :=
  ∃ p : Time, p ≤ T ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
    best (3/4) n full (T - p) T x y = ↑q ∧
    z * b < q - (p : ℝ) * v + l / 2 * |(x : ℝ) - y|

/-- Some flat maximizing path to zero in duration T visits a site at distance more than R. The
word is read backwards from zero, and every prefix counts. -/
def Escape (n : Counts) (T : Time) (R : ℝ) : Prop :=
  ∃ (cs : List ℤ) (x : ℤ),
    moves (3/4) n full 0 0 (Ioc 0 T) cs x
      (score (3/4) n full 0 (Cell.initialWindow T) .output 0) ∧
    ∃ k : ℕ, k ≤ cs.length ∧ R < |((cs.take k).sum : ℝ)|

/-- S1. The first event is for all durations together, the second for one fixed duration. One
connection time τ(T) serves every given site. -/
def Displacement (P : Measure Ω) (N : Ω → Counts) (v C c : ℝ)
    (B h : Time → ℝ) (τ : Time → Time) : Prop :=
  ∀ T : Time, 1 ≤ T →
    let W := reach B h T
    (∀ z : ℝ, 1 ≤ z →
      (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ W) →
        P.real {ω | Excess (N ω) T J v (B T) (h T) z} ≤ C * Real.exp (-(c * z))) ∧
      (∀ p : Time, p ≤ T →
        P.real {ω | z * B T < (p : ℝ) * v - field N p 0 0 ω} ≤ C * Real.exp (-(c * z))) ∧
      P.real {ω | Escape (N ω) T (C * z * W)} ≤ C * Real.exp (-(c * z))) ∧
    ∀ x : ℤ, |(x : ℝ)| ≤ W →
      P.real {ω | best (3/4) (N ω) full 0 (τ T) x 0 < ↑((τ T : ℝ) * v - C * B T)} ≤ 1 / 4

/-- E:sh-scales-2, with the comparison of the slopes at two ages from its proof. -/
def Ratios (B h : Time → ℝ) (C c ζ : ℝ) : Prop :=
  ∀ t T : Time, 1 ≤ t → t ≤ T →
    let r := (T : ℝ) / t
    let d := (B T / T) / (B t / t)
    r ^ (1 / 8 : ℝ) ≤ B T / B t ∧ B T / B t ≤ C * r ^ (1 - ζ) ∧
    c * r ^ (1 / 8 : ℝ) ≤ reach B h T / reach B h t ∧
    reach B h T / reach B h t ≤ C * r ∧
    min 1 d ≤ h T / h t ∧ h T / h t ≤ max 1 d

/-- E:sh-scales-3. The profile of law ν is independent of the clocks. It evolves without repinning
on the clocks of the flat evolution. -/
def PastBounds (P : Measure Ω) (N : Ω → Counts) (ν : Measure (Profile ℝ))
    (v C : ℝ) (B h : Time → ℝ) : Prop :=
  ∀ t : Time, 1 ≤ t →
    let Y := fun z : Profile ℝ × Ω => run (3/4) (N z.2) full 0 z.1 t
    (∀ n : ℤ, ∫ p, |p n| ∂ν ≤ C * (B t + |(n : ℝ)| * h t)) ∧
    (∫ z, |Y z 0 - (t : ℝ) * v| ∂ν.prod P) ≤ C * B t ∧
    (∫ z, |grad (Y z) 0 - Equilibrium.bond N t 0 0 z.2| ∂ν.prod P) ≤ C * h t

/-- S1 and S2 for the speed g, the deviations L and the law ν of I3 at slope zero. For each small
fixed cap h₀ the constants, scales and connection times come before the clocks. -/
def Bounds (g : ℝ → ℝ) (L : Time → ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h₀ ∈ Ioc 0 δ,
    ∃ (B h : Time → ℝ) (τ : Time → Time) (C c ζ : ℝ),
      0 < C ∧ 0 < c ∧ 0 < ζ ∧ Envelope g L B h h₀ ∧ Ratios B h C c ζ ∧
      (∀ T : Time, 1 ≤ T → (τ T : ℝ) ≤ C * T) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        Displacement P N (g 0) C c B h τ ∧ PastBounds P N ν (g 0) C B h

/-- E:sh-scales-4 for each small fixed cap: the decay of the slope of every envelope with this
cap, and a power lower bound for κ. -/
def Decay (g : ℝ → ℝ) (L : Time → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h₀ ∈ Ioc 0 δ,
    ∃ σ q C c : ℝ, 0 < σ ∧ 1 < q ∧ 0 < C ∧ 0 < c ∧
      (∀ B h : Time → ℝ, Envelope g L B h h₀ →
        ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)) ∧
      ∀ b : ℝ, |b| ≤ h₀ → c * |b| ^ q ≤ g b - g 0

/-- E:sh-scales-5. For each b the same two sequences serve every index j. -/
def SecantGaps (g : ℝ → ℝ) : Prop :=
  ∃ p c : ℝ, 1 ≤ p ∧ 0 < c ∧ ∀ b ∈ Ioc (0 : ℝ) 1,
    ∃ u d : ℕ → ℝ, ∀ j : ℕ,
      let x := u (j + 1)
      let y := d j
      let z := u j
      let κ := fun r : ℝ => g r - g 0
      let left := (κ y - κ x) / (y - x)
      let right := (κ z - κ y) / (z - y)
      0 < x ∧ x < y ∧ y < z ∧ z ≤ b / 2 ∧
        c * b ^ p * (2 : ℝ) ^ (-(p * j)) ≤ min (y - x) (z - y) * (right - left)

end TetrominoDeposition.Sh.Upright.Scale

namespace TetrominoDeposition.Sh

open Graphical Upright

/-- The conclusion of I4a: S1 and S2 for the bar. -/
def UprightEnvelope.{u} : Prop :=
  ∃ (g : ℝ → ℝ) (L : Time → ℝ) (ν : Measure (Profile ℝ)),
    Scale.Common.{u} g L ∧ Equilibrium.Attains.{u} 0 ν ∧ Equilibrium.Gain.{u} (g 0) ν ∧
    Tilts.CommonPast.{u} 0 ν ∧ Scale.Bounds.{u} g L ν

/-- The conclusion of I4b: S3 for the bar. -/
def UprightSecants.{u} : Prop :=
  ∀ (g : ℝ → ℝ) (L : Time → ℝ), Scale.Common.{u} g L → Scale.Decay g L ∧ Scale.SecantGaps g

/-- **I4a**, S1 and S2 of P:sh-bar-contact, from I1, I2 and I3. -/
def UprightEnvelopeFromTilts.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Tilts.NearZero.{u} →
    UprightEnvelope.{u}

/-- **I4b**, S3 of P:sh-bar-contact, from I1, I2, I3 and I4a. -/
def UprightSecantsFromEnvelope.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u}

end TetrominoDeposition.Sh
