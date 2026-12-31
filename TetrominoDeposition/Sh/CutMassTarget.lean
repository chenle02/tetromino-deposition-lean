/-
Le Chen. T:sh-order, B2–B4. Encounters, witnesses and mass at square cuts. Book, Chapter
20 (L:sh-b2, L:sh-b3, L:sh-b4). Statement only.
-/
module

public import TetrominoDeposition.Sh.RightSiteTarget
public import TetrominoDeposition.Sh.VacancyWindowsTarget
public import TetrominoDeposition.Shells.Variables.Scales
public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange

universe u

namespace Cuts

/-- The Q1 velocity in anchor units, common to every realization. -/
def Speed (g : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
      ∀ h : ℝ, Cell.velocity P N (fun _ _ => (10,false)) (2*h) / 2 = g h

def eta (S : Variables.Scales) : ℝ := min S.a (1 - 2*S.b)

/-- n is the reference size, T the full duration N in the book. -/
structure Data where
  n : ℝ
  T : Time
  a : ℝ
  A : Sources
  j : ℤ
  r : ℝ

namespace Data

variable (d : Data)

def right : Sources := single d.j d.r

/-- E:sh-cuts-1. The right site is the largest start. -/
def Allowed (S : Variables.Scales) (C₀ c₀ : ℝ) : Prop :=
  1 ≤ d.n ∧ d.n ≤ (d.T : ℝ) ∧ (d.T : ℝ) ≤ d.n ^ C₀ ∧
  d.a ∈ Icc 0 (eta S / 4) ∧ (d.j = 0 ∨ ∃ i, d.A.site i = 0) ∧
  ∀ i, d.A.site i < d.j ∧
    c₀ * d.n ^ (-d.a) * S.W d.n ≤ (d.j : ℝ) - d.A.site i ∧
    (d.j : ℝ) - d.A.site i ≤ C₀ * d.n ^ d.a * S.W d.n

/-- Both paths go all the way to the free end. Slack includes the offer. -/
def nearWinner (m : Counts) (A : Sources) (h : ℝ) (p : History) : Prop :=
  path m (pre d.T) (post 0) p ∧
    ∃ v, fromList A p v ∧ Vacancy.maximum m d.T A - v ∈ Icc 0 h

/-- An encounter may use either face. The same face ends both closed prefixes. -/
def encounter (m : Counts) (h t : ℝ) (x : ℤ) : Prop :=
  t ∈ Ioo 0 (d.T : ℝ) ∧ ∃ e : Bool,
    let c := layer (d.T - t.toNNReal, e)
    ∃ p q, d.nearWinner m d.A h p ∧ d.nearWinner m d.right h q ∧
      p.site c = x ∧ |(q.site c : ℝ) - x| ≤ h ∧
      (p.restrict (pre d.T) c).Apart (q.restrict (pre d.T) c) none

def pairs (D : ℝ) (m : Counts) : Set (ℤ × ℤ) :=
  {ix | ∃ t ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ) + 1),
    d.encounter m (Real.log (2 + (d.T : ℝ)) ^ D) t ix.2}

def count (D : ℝ) (m : Counts) : ℝ := (Measure.count (d.pairs D m)).toReal

/-- A measurable version of the entire membership relation, with
finiteness before conversion of the counting measure to a real number. -/
def Readable (D : ℝ) : Prop :=
  ∃ E : Set ((ℤ × ℤ) × Counts), MeasurableSet E ∧
    ∀ m, good m → (d.pairs D m).Finite ∧ ∀ ix, (ix,m) ∈ E ↔ ix ∈ d.pairs D m

def weight (m : Counts) (o : Cut) : ℝ :=
  Vacancy.X m d.T d.A d.right o + Vacancy.Y m d.T d.A d.right o

def contributes (m : Counts) (o : Cut) : Prop :=
  o.1 ∈ Ioo 0 (d.T : ℝ) ∧ (∀ i, ¬ring m i (d.T - o.1.toNNReal)) ∧
    0 < d.weight m o

/-- Every ordinary layer, including the two faces of each launch. -/
def Control (m : Counts) (C₅ R : ℝ) : Prop :=
  ∀ c : Layer, Span (pre d.T) c → Span c (post 0) →
    let D := Vacancy.rows m d.T d.A d.right c
    (∀ i, D.A i ≠ ⊥ ∨ D.B i ≠ ⊥ → |(i : ℝ)| ≤ C₅ * d.T) ∧
    (∀ i, D.H i = ↑(Vacancy.height D i)) ∧
    ∀ i k : ℤ, |(i : ℝ)| ≤ C₅ * d.T + 5 → |i - k| ≤ 3 →
      |Vacancy.height D i - Vacancy.height D k| ≤ R

/-- One event controls all contributing cuts and all sufficiently high caps. -/
def WitnessEvent (m : Counts) (C₅ P₅ : ℝ) : Prop :=
  let R := Real.log (2 + d.n) ^ P₅
  d.Control m C₅ R ∧ ∀ o, d.contributes m o →
    Vacancy.Witnesses m d.T d.A d.right o (5*R+5) ∧
    ∀ L : ℝ, 5*R+5 ≤ L →
      Vacancy.capped m d.T d.A d.right o L = Vacancy.X m d.T d.A d.right o

def mass (m : Counts) (U : Set Cut) : ℝ :=
  ∫ o in U, d.weight m o ∂cuts 1 d.T

def removed (m : Counts) (L : ℝ) (o : Cut) : ℝ :=
  Vacancy.X m d.T d.A d.right o - Vacancy.capped m d.T d.A d.right o L

def loss (m : Counts) (L : ℝ) : ℝ := ∫ o, d.removed m L o ∂cuts 1 d.T

def LateRegime (S : Variables.Scales) (ζ : ℝ) : Prop :=
  (d.T : ℝ) = d.n ^ (1 + ζ) ∧ d.a ≤ eta S * ζ / 8

end Data

def Bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (p K : ℝ) : Prop :=
  MemLp Z (ENNReal.ofReal p) P ∧ lpNorm Z (ENNReal.ofReal p) P ≤ K

variable (S : Variables.Scales) (C₀ c₀ : ℝ)

/-- Both the bound and its threshold precede the realization, size,
horizon, exponent a, sites, list length and all offers. -/
def Uniform (F : ℝ → (Ω : Type u) → [MeasurableSpace Ω] →
    Measure Ω → (Ω → Counts) → Data → Prop) : Prop :=
  ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data,
        n₀ ≤ d.n → d.Allowed S C₀ c₀ → F C Ω P N d

/-- L:sh-b2. The early test includes the whole bin containing the cutoff. -/
def CountsBound : Prop :=
  ∀ D : ℝ, 1 ≤ D →
    (∀ d : Data, d.Allowed S C₀ c₀ → d.Readable D) ∧
    (∀ p ε : ℝ, 1 ≤ p → 0 < ε → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
      Bound P (fun ω => d.count D (N ω)) p (C * d.n ^ ε)) ∧
    ∀ ε J : ℝ, 0 < ε → 0 < J → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
      d.a ≤ eta S * ε / 2 →
        P.real {ω | ∃ ix ∈ d.pairs D (N ω), (ix.1 : ℝ) ≤ d.n ^ (1-ε)} ≤ C * d.n ^ (-J)

/-- L:sh-b3. The strict order needs no exceptional event. -/
def StrictLabels : Prop :=
  ∀ d : Data, d.Allowed S C₀ c₀ → ∀ m, good m → ∀ o, d.contributes m o →
    ∃ b : ℝ, Vacancy.boundary (Vacancy.atAge m d.T d.A d.right o.1) b o.2

def WitnessBound (C₅ P₅ : ℝ) : Prop :=
  ∀ J : ℝ, 0 < J → Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
      ∀ ω ∈ E, good (N ω) ∧ d.WitnessEvent (N ω) C₅ P₅

/-- L:sh-b4. Integrability prevents a default zero for any of these integrals. -/
def MassBound (P₅ : ℝ) : Prop :=
  (∀ p ε : ℝ, 1 ≤ p → 0 < ε → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
    (∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.T)) ∧
    Bound P (fun ω => d.mass (N ω) univ) p (C * d.n ^ ε)) ∧
  (∀ p ε J : ℝ, 1 ≤ p → 0 < ε → 0 < J → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
    d.a ≤ eta S * ε / 2 →
    Bound P (fun ω => d.mass (N ω) {o | o.1 ≤ d.n ^ (1-ε)}) p (C * d.n ^ (-J))) ∧
  (∃ b₀ : ℝ, P₅ < b₀ ∧ ∀ p J : ℝ, 1 ≤ p → 0 < J →
    Uniform.{u} S C₀ c₀ fun C _ _ P N d => ∀ L : ℝ, Real.log (2 + d.n) ^ b₀ ≤ L →
      (∀ᵐ ω ∂P, Integrable (d.removed (N ω) L) (cuts 1 d.T)) ∧
      Bound P (fun ω => d.loss (N ω) L) p (C * d.n ^ (-J))) ∧
  ∀ ζ : ℝ, ζ ∈ Ioo 0 (1/2) → ∃ δ : ℝ, 0 < δ ∧
    (∀ p : ℝ, 1 ≤ p → Uniform.{u} S C₀ c₀ fun C _ _ P N d => d.LateRegime S ζ →
      Bound P (fun ω => d.mass (N ω) {o | (d.T : ℝ)/2 ≤ o.1}) p (C * d.n ^ (-δ/p))) ∧
    Uniform.{u} S C₀ c₀ fun C _ _ P N d => d.LateRegime S ζ →
      y P N d.T d.A d.j d.r ∈ Icc (1 - C * d.n ^ (-δ)) 1

end Cuts

/-- B2–B4 on the full common range of sizes and durations. B3 and B4
use the same exponent P₅ for each sufficiently large fixed C₅. -/
def AnchorCutMass : Prop :=
  ∀ (g : ℝ → ℝ) (S : Variables.Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ C₀ c₀ : ℝ, 2 ≤ C₀ → 0 < c₀ →
      Cuts.CountsBound.{u} S C₀ c₀ ∧ Cuts.StrictLabels S C₀ c₀ ∧
      ∃ K : ℝ, 0 < K ∧ ∀ C₅ : ℝ, K ≤ C₅ → ∃ P₅ : ℝ, 0 < P₅ ∧
        Cuts.WitnessBound.{u} S C₀ c₀ C₅ P₅ ∧ Cuts.MassBound.{u} S C₀ c₀ P₅

end TetrominoDeposition.Sh
