/-
Le Chen. Statements only: L:mix-cuts (the number of near encounters),
L:mix-cut-mass (E:mix-66, the total weight, early cuts and truncation) and L:mix-cut-late
(E:mix-67, late cuts and meetings), with constants common to all fractions 0 < α ≤ 1. All
probabilities are for the clocks of one diagram X, over ω. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutWitnessTarget
public import TetrominoDeposition.Mix.MeetTarget
public import TetrominoDeposition.Mix.MeetingCountTarget
public import TetrominoDeposition.Mix.RadiiTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

/-! ### The setting of S:mix-cuts -/

/-- E:mix-43 with its constants named. `UniformPowerRatio` says that such constants exist. The
later units refer to the same a and b. -/
def PowerRatioWith.{v} (a b R t₀ : ℝ) : Prop :=
  0 < a ∧ a < b ∧ b < 1/2 ∧ 1 ≤ R ∧ 1 ≤ t₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r t A B : ℝ), t₀ ≤ r → r ≤ t →
      IsScale X r A → IsScale X t B →
      (t / r) ^ a / R ≤ B / A ∧ B / A ≤ R * (t / r) ^ b ∧ B / A ≤ Real.sqrt (t / r)

/-- η = min(a, μ) with μ = 1 - 2b. -/
def gapPower (a b : ℝ) : ℝ := min a (1 - 2 * b)

/-- The two lists: all sites are to the left of the single site j, one start is zero, the diameter
of all starts is at most C₀ n^g W and the gap is at least c₀ n^(-g) W, where W = A_n². The offers
are arbitrary. For C₀ = 4 and c₀ = 1/4 this is `Offers.allowed`. -/
def CutLists (C₀ c₀ n W g : ℝ) (l : Ordered.Offers) : Prop :=
  (l.j = 0 ∨ ∃ i, l.site i = 0) ∧ ∀ i, l.site i < l.j ∧
    c₀ * n ^ (-g) * W ≤ (l.j : ℝ) - l.site i ∧ (l.j : ℝ) - l.site i ≤ C₀ * n ^ g * W

/-- Q holds from the size n₀ on, for every fraction, every horizon with n ≤ N ≤ n^C₀, where
N = α hor n is the sticky one, every gap exponent g in [0, G] and all lists and offers. The
threshold n₀ is chosen before all of these. Q reads the diagram, the family with the caps of the
book, the size and the sample. -/
def ForLists.{v} (C₀ c₀ G : ℝ) (n₀ : ℕ)
    (Q : ∀ (S : Type v) [MeasurableSpace S], Diagram S → PFamily S → ℕ → Sample S → Prop) :
    Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
    GoodSetP X.law X.N X.B hor good →
    ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ X.α * hor n → X.α * hor n ≤ (n : ℝ) ^ C₀ →
      ∀ A : ℝ, IsScale X n A → ∀ g ∈ Icc 0 G, ∀ l : Ordered.Offers,
        CutLists C₀ c₀ n (A ^ 2) g l →
          Q S X (stickyFamily X hor good) n ((stickyFamily X hor good).sample n l)

section OneDiagram

variable {S : Type*} [MeasurableSpace S]

/-- The norm of order p. -/
def lpSize (P : Measure S) (p : ℝ) (Z : S → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, Z ω ^ p ∂P) ^ (1 / p)

/-- Λ_o = X_o + Y_o in sticky units. A price is quadratic in the scores, so it takes the factor
d² = α. The meeting weight stays the same. -/
def stickyWeight (X : Diagram S) (s : Sample S) (o : Cut) (ω : S) : ℝ :=
  X.α * s.price o ω + s.meeting o ω

/-- The integral of Λ over the cuts of E. The measure ν of the family is dt times counting measure
in the sticky time t, and the first coordinate of a cut is the physical time t / α. -/
def stickyMass (X : Diagram S) (F : PFamily S) (n : ℕ) (s : Sample S) (E : Set Cut) (ω : S) :
    ℝ≥0∞ :=
  ∫⁻ o in E, ENNReal.ofReal (stickyWeight X s o ω) ∂F.ν n

/-- The integral of X - X^L, with the cap L in sticky units. -/
def lostMass (X : Diagram S) (F : PFamily S) (n : ℕ) (s : Sample S) (L : ℝ) (ω : S) : ℝ≥0∞ :=
  ∫⁻ o, ENNReal.ofReal (X.α * (s.price o ω - s.capped (L / X.d) o ω)) ∂F.ν n

end OneDiagram

/-! ### The three lemmas -/

/-- **L:mix-cuts.** Z_D is the number of pairs (i, x), with i a sticky unit of time, at which two
paths, one from each list, are close and disjoint so far, at slack and distance at most
log^D(2+N). First: its norms are at most K n^ε. K depends on the exponents, C₀, p and ε, and not on
the gap constant c₀ or on D. Second: if g ≤ ηε/2 there is no such pair through the sticky time
n^(1-ε), off an event of probability n^(-J). -/
def UniformCutCount.{v} : Prop :=
  ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ → ∀ C₀ : ℝ, 2 ≤ C₀ →
    (∀ p ε : ℝ, 1 ≤ p → 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ c₀ D : ℝ, 0 < c₀ → 1 ≤ D →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ (gapPower a b / 4) n₀ fun _ _ X _ n s =>
        lpSize X.law p (s.count D) ≤ ENNReal.ofReal (K * (n : ℝ) ^ ε)) ∧
    ∀ ε J c₀ D : ℝ, 0 < ε → 0 < J → 0 < c₀ → 1 ≤ D →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ForLists.{v} C₀ c₀ (min (gapPower a b / 4) (gapPower a b * ε / 2)) n₀ fun _ _ X _ n s =>
          X.law.real {ω | ∃ q : ℤ × ℤ, (q, ω) ∈ s.counted D ∧ (q.1 : ℝ) ≤ (n : ℝ) ^ (1 - ε)} ≤
            (n : ℝ) ^ (-J)

/-- **L:mix-cut-mass**, E:mix-66. The norms of the total weight are at most M n^ε. If g ≤ ηε/2,
those of the weight through the sticky time n^(1-ε) are at most n^(-J). So are those of the loss
by truncation at any L ≥ log^4(2+n) in sticky units. -/
def UniformCutWeights.{v} : Prop :=
  ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ → ∀ C₀ : ℝ, 2 ≤ C₀ →
    (∀ p ε : ℝ, 1 ≤ p → 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ c₀ : ℝ, 0 < c₀ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ (gapPower a b / 4) n₀ fun _ _ X F n s =>
        lpSize X.law p (stickyMass X F n s univ) ≤ ENNReal.ofReal (M * (n : ℝ) ^ ε)) ∧
    (∀ p ε J c₀ : ℝ, 1 ≤ p → 0 < ε → 0 < J → 0 < c₀ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ForLists.{v} C₀ c₀ (min (gapPower a b / 4) (gapPower a b * ε / 2)) n₀ fun _ _ X F n s =>
          lpSize X.law p (stickyMass X F n s {o | X.α * o.1 ≤ (n : ℝ) ^ (1 - ε)}) ≤
            ENNReal.ofReal ((n : ℝ) ^ (-J))) ∧
    ∀ p J c₀ : ℝ, 1 ≤ p → 0 < J → 0 < c₀ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ (gapPower a b / 4) n₀ fun _ _ X F n s =>
        ∀ L : ℝ, Real.log (2 + n) ^ 4 ≤ L →
          lpSize X.law p (lostMass X F n s L) ≤ ENNReal.ofReal ((n : ℝ) ^ (-J))

/-- **L:mix-cut-late**, E:mix-67, for the horizon N = n^(1+ζ) and g ≤ ηζ/8. The exponent δ depends
on ζ alone. Off one event of probability n^(-4δ) the two rightmost winners meet and almost no cut
after N/2 has weight. So the meeting weights have total mean between 1 - n^(-4δ) and 1. The norm of
order p of the weight after N/2 is at most M n^(-δ/p). -/
def UniformLateCuts.{v} : Prop :=
  ∀ ζ ∈ Ioo (0:ℝ) (1/2), ∃ δ : ℝ, 0 < δ ∧
    ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ → ∀ C₀ : ℝ, 2 ≤ C₀ →
      (∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ForLists.{v} C₀ c₀ (gapPower a b * ζ / 8) n₀ fun _ _ X F n s =>
          X.α * F.N n = (n : ℝ) ^ (1 + ζ) →
            X.law.real {ω | ω ∉ s.meets ∨
              ¬ ∀ᵐ o ∂F.ν n, F.N n / 2 ≤ o.1 → stickyWeight X s o ω = 0} ≤
                (n : ℝ) ^ (-(4 * δ)) ∧
            1 ≤ ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂F.ν n ∂X.law +
              ENNReal.ofReal ((n : ℝ) ^ (-(4 * δ))) ∧
            ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂F.ν n ∂X.law ≤ 1) ∧
      ∀ p : ℝ, 1 ≤ p → ∃ M : ℝ, 1 ≤ M ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ForLists.{v} C₀ c₀ (gapPower a b * ζ / 8) n₀ fun _ _ X F n s =>
          X.α * F.N n = (n : ℝ) ^ (1 + ζ) →
            lpSize X.law p (stickyMass X F n s {o | F.N n / 2 ≤ o.1}) ≤
              ENNReal.ofReal (M * (n : ℝ) ^ (-(δ / p)))

/-! ### The inputs

The identities of D1 and the first two parts of D2 (`CutSizes`, `CutPrice`) are proved without
inputs, so they are not hypotheses here. -/

/-- L:mix-cuts from the scale, the range of near winners (L:mix-a44, C6), the shells and good radii
(C8, C9) and the conditional count (L:mix-a62, D5). -/
def CutCountSupply.{v} : Prop :=
  UniformScale.{v} → UniformOrdinary.{v} → UniformShell.{v} → UniformShellCount.{v} →
    UniformGoodRadius.{v} → UniformMeetingCount.{v} → UniformCutCount.{v}

/-- L:mix-cut-mass from the witnesses (D2) and L:mix-cuts. -/
def CutWeightSupply.{v} : Prop :=
  UniformScale.{v} → CutWitness.{v} → UniformCutCount.{v} → UniformCutWeights.{v}

/-- L:mix-cut-late from the witnesses (D2), the common site (L:mix-a55, D8) and L:mix-cut-mass. -/
def LateCutSupply.{v} : Prop :=
  UniformScale.{v} → CutWitness.{v} → UniformCommon.{v} → UniformCutWeights.{v} →
    UniformLateCuts.{v}

end TetrominoDeposition.Mix
