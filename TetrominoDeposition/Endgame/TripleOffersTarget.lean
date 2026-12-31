/-
Le Chen. Offered maxima at the middle time and for two normalized triples. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget
public import TetrominoDeposition.Endgame.TripleMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

/-- A row records reachability and the reward minus n times the speed.
In the first interval there is one row per output site. -/
abbrev Row := ℤ → Bool × ℝ
abbrev Rows := ℤ → Row

def sites (r : ℕ) (a : Row) : Finset ℤ :=
  (Gaussian.radius r).filter fun i => (a i).1 = true

/-- The empty case is excluded on the rows used in the estimates. -/
def best (r : ℕ) (a : Row) (X : Profile ℝ) : ℝ :=
  if h : (sites r a).Nonempty then
    Gaussian.offered (sites r a) h (fun i => (a i).2) X
  else 0

def window (b : ℕ → ℝ) (d : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ d * b n ^ 2⌋₊

def cut (b : ℕ → ℝ) (d₀ : ℝ) (n : ℕ) : ℕ :=
  ⌊2 * (n : ℝ) ^ d₀ * b n ^ 2⌋₊

def Pinned (μ : Gaussian.Law) : Prop :=
  ∀ᵐ X ∂μ, X 0 = 0

/-- E:tt-gaussian for a stationary first law, E:tt-middle for the middle law. -/
def Compare (b : ℕ → ℝ) (d e : ℝ) (μ : ℕ → Gaussian.Law) (ν : Gaussian.Law) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ Gaussian.radius (window b d n) →
    ∀ f : ℤ → ℝ, Integrable (Gaussian.offered I hI f) (μ n) ∧
      Integrable (Gaussian.offered I hI f) ν ∧
      |(∫ X, Gaussian.offered I hI f X ∂μ n) - (∫ X, Gaussian.offered I hI f X ∂ν)| ≤
        C * b n * (n : ℝ) ^ (-e)

/-- Maximum discrepancy after pinning the restricted output at zero.
The last component of w is the actual pinned output. -/
def cost (m k : ℕ) (w : (Rows × Profile ℝ) × Profile ℝ) : ℝ :=
  Gaussian.oscillation m 0 (fun j => w.2 j - best k (w.1.1 j) w.1.2)

/-- First interval, with input σ independent of the rows. The coupling
retains the actual output law τ and bounds the cost on the whole window. -/
def First (b : ℕ → ℝ) (d₀ e : ℝ) (ρ : ℕ → Measure Rows)
    (σ : Gaussian.Law) (τ : ℕ → Gaussian.Law) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let m := window b d₀ n
    let k := cut b d₀ n
    (∀ᵐ a ∂ρ n, ∀ j ∈ Gaussian.radius m, (sites k (a j)).Nonempty) ∧
    (∀ j ∈ Gaussian.radius m,
      Integrable (fun w : Rows × Profile ℝ => best k (w.1 j) w.2) ((ρ n).prod σ)) ∧
    ∃ γ : Measure ((Rows × Profile ℝ) × Profile ℝ), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = (ρ n).prod σ ∧ γ.map Prod.snd = τ n ∧
      Integrable (cost m k) γ ∧ (∫ w, cost m k w ∂γ) ≤ C * b n * (n : ℝ) ^ (-e)

/-- The restricted second gain and the two endpoints, in that order. -/
def triple (B : ℝ) (r : ℕ) (w : Row × Profile ℝ) : Three.Point :=
  ![best r w.1 w.2 / B, w.2 r / B, w.2 (-(r : ℤ)) / B]

/-- One law of second-interval rewards, independent of each pinned input. -/
def Second (b : ℕ → ℝ) (r : ℕ → ℕ) (ρ : ℕ → Measure Row)
    (μ : ℕ → Gaussian.Law) (ν : Gaussian.Law) (P Q : ℕ → Measure Three.Point) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∀ᵐ a ∂ρ n, (sites (r n) a).Nonempty) ∧
    P n = ((ρ n).prod (μ n)).map (triple (b n) (r n)) ∧
    Q n = ((ρ n).prod ν).map (triple (b n) (r n))

end Offers

/-- E:tt-middle. The stationary input σ gives the same law after pinning.
The Gaussian input ν gives the law μ n at the middle time. -/
def MiddleOffers : Prop :=
  ∀ (b : ℕ → ℝ) (d d₀ e : ℝ) (D : ℝ≥0), Doubling.Scale b →
    0 < d₀ → d₀ < d → 0 < e → 0 < D →
    ∀ (σ ν : Gaussian.Law) [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
      (μ : ℕ → Gaussian.Law) [∀ n, IsProbabilityMeasure (μ n)]
      (ρ : ℕ → Measure Offers.Rows) [∀ n, IsProbabilityMeasure (ρ n)],
    Gaussian.Walk ν D → Offers.Pinned σ → (∀ᶠ n : ℕ in atTop, Offers.Pinned (μ n)) →
    Offers.Compare b d e (fun _ => σ) ν →
    Offers.First b d₀ e ρ σ (fun _ => σ) → Offers.First b d₀ e ρ ν μ →
    Offers.Compare b d₀ e μ ν

/-- E:tt-three. Use the two moment inputs of DoubleMoments for integrability.
The constant and time threshold must work for every real threshold triple. -/
def TripleOffers : Prop :=
  ∀ (b : ℕ → ℝ) (d₀ ε e : ℝ), Doubling.Scale b → 0 < ε → ε < d₀ → 5 * ε < e →
    ∀ (μ : ℕ → Gaussian.Law) [∀ n, IsProbabilityMeasure (μ n)]
      (ν : Gaussian.Law) [IsProbabilityMeasure ν]
      (ρ : ℕ → Measure Offers.Row) [∀ n, IsProbabilityMeasure (ρ n)]
      (P Q : ℕ → Measure Three.Point) [∀ n, IsProbabilityMeasure (P n)]
      [∀ n, IsProbabilityMeasure (Q n)],
    (∀ᶠ n : ℕ in atTop, Offers.Pinned (μ n)) → Offers.Pinned ν →
    Offers.Compare b d₀ e μ ν → Offers.Second b (Doubling.radius b ε) ρ μ ν P Q →
    Three.Moments P ε → Three.Moments Q ε →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ z : Three.Point,
      |(∫ x, Three.offer z x ∂P t) - (∫ x, Three.offer z x ∂Q t)| ≤
        A * (t : ℝ) ^ (-e)

end TetrominoDeposition.Endgame
