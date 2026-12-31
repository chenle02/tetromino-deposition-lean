/-
Le Chen. T:sh-order, R1. Positive square cuts and the six options. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.CutMassTarget
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)

universe u

namespace Refill

def scales (ρ n : ℝ) : Finset ℕ :=
  Finset.Ico ⌈(1-ρ/2) * Real.log n / Real.log 2⌉₊
    (⌊(1-ρ/4) * Real.log n / Real.log 2⌋₊ + 1)

def Most (ρ n e : ℝ) (F : ℕ → Prop) : Prop :=
  let I := scales ρ n
  I.Nonempty ∧ ((I.filter fun j => ¬ F j).card : ℝ) ≤ e * I.card

def cap (b₀ n : ℝ) := Real.log (2+n) ^ b₀

def Regime (S : Scales) (ρ ζ : ℝ) (d : Data) : Prop :=
  d.Allowed S 4 (1/4) ∧ d.LateRegime S ζ ∧ d.a ≤ eta S * ρ / 16

def trial (d : Data) (m : Counts) (o : Cut) : Vacancy.Trial :=
  ⟨m, d.T, d.A, d.right, o⟩

/-- The free diameter exponent from IV.3(1), restricted to the
two requested lists. The event controls all ordinary layers. -/
def Diameter (S : Scales) (c₁ : ℝ) : Prop :=
  ∃ K T₀ : ℝ, 0 < K ∧ 1 ≤ T₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, T₀ ≤ (d.T : ℝ) →
      ∀ A ∈ ({d.A,d.right} : Set Sources), (∀ i, |(A.site i : ℝ)| ≤ (d.T : ℝ)^2) →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ K * (d.T : ℝ)^(-c₁) ∧
        ∀ ω ∈ E, ∀ p q, d.nearWinner (N ω) A (S.B ((d.T : ℝ)^(3/4 : ℝ))) p →
          d.nearWinner (N ω) A (S.B ((d.T : ℝ)^(3/4 : ℝ))) q →
          ∀ c, Span (pre d.T) c → Span c (post 0) →
            |(p.site c : ℝ) - q.site c| ≤ (d.T : ℝ)^(-c₁) * S.W d.T

def AtCut (o : Cut) (p : History) (i : ℤ) (q : History) (w : ℝ) : Prop :=
  |(p.finish : ℝ) - o.2| ≤ w ∧ |(i : ℝ) - o.2| ≤ w ∧ |(q.start : ℝ) - o.2| ≤ w

/-- One witness pair before the universal quantifier over radii. -/
def Small (S : Scales) (ρ L ε : ℝ) (d : Data) (m : Counts) (o : Cut) : Prop :=
  let s := trial d m o
  Vacancy.Witnesses m d.T d.A d.right o L ∧
    ∀ j ∈ scales ρ d.n, let r := radius j
      L ≤ ε * S.B r ∧
      ∀ opt ∈ sixOptions, ∀ J p i q v, s.Runs opt J p i q v →
        v ≤ s.best J + ε * S.B r ∧
        (s.best J - 5*L ≤ v → AtCut o p i q (ε * S.W r))

variable {Ω : Type u} [MeasurableSpace Ω]

def mass (P : Measure Ω) (N : Ω → Counts) (d : Data) : Measure (Cut × Ω) :=
  ((cuts 1 d.T).prod P).withDensity fun x => ENNReal.ofReal (d.weight (N x.2) x.1)

def Discard (ρ : ℝ) (N : Ω → Counts) (d : Data) (E : Set Ω) :
    Set (Cut × Ω) :=
  {x | x.1 ∉ bulk d.n d.T ρ ∨ x.2 ∉ E ∨ ¬ (trial d (N x.2) x.1).Quiet}

def Retain (S : Scales) (ρ b₀ : ℝ) (P : Measure Ω) (N : Ω → Counts)
    (d : Data) (C c : ℝ) (E : Set Ω) : Prop :=
  MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n^(-c) ∧
  mass P N d (Discard ρ N d E) ≤ ENNReal.ofReal (C * d.n^(-c)) ∧
  ∀ ω ∈ E, good (N ω) ∧ ∀ o ∈ bulk d.n d.T ρ, d.contributes (N ω) o →
    Small S ρ (cap b₀ d.n) (C * d.n^(-c)) d (N ω) o

/-- Actual-cut IV.2 range and motion tests. Quantify over all six
options and include both faces at the two offsets. -/
def Window (S : Scales) (L r Z w h : ℝ) (s : Vacancy.Trial) : Prop :=
  ∀ opt ∈ sixOptions, ∀ J p i q v, s.Runs opt J p i q v →
    s.best J - 5*L ≤ v → AtCut s.o p i q (min 1 (w/2) * S.W r) →
    AtCut s.o p i q (Z * S.W r) ∧
    ∀ a, IsLayer none a → |time a| ≤ 8*r →
      let x := if time a ≤ 0 then p.site (s.place a) else q.site (s.place a)
      |(x : ℝ) - s.o.2| ≤ Z * S.W r ∧
      (|time a| = h*r → |(x : ℝ) - s.o.2| ≤ w * S.W r)

def Rare (ρ K : ℝ) (d : Data) (P : Measure Ω) (F : Set (Cut × Ω)) : Prop :=
  MeasurableSet F ∧ F ⊆ bulk d.n d.T ρ ×ˢ univ ∧
    ∀ o ∈ bulk d.n d.T ρ, P.real {ω | (o,ω) ∈ F} ≤ K * d.n^(-20 : ℝ)

/-- Any measurable test with the fixed-cut estimate can be used,
including tests on a space enlarged with independent auxiliary clocks. -/
def Lift (S : Scales) (ρ ζ : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
      (∀ F, Rare ρ K d P F → mass P N d F ≤ ENNReal.ofReal (C * d.n^(-13 : ℝ))) ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
        (M : Ω' → Counts), Clocks Q M → ∀ l : Data, l.n = d.n → l.a = d.a →
        Regime S ρ ζ l → ∀ F : Set ((Cut × Ω) × (Cut × Ω')), MeasurableSet F →
        F ⊆ (bulk d.n d.T ρ ×ˢ univ) ×ˢ (bulk l.n l.T ρ ×ˢ univ) →
        (∀ o ∈ bulk d.n d.T ρ, ∀ o' ∈ bulk l.n l.T ρ,
          (P.prod Q).real {z | ((o,z.1),(o',z.2)) ∈ F} ≤ K * d.n^(-20 : ℝ)) →
        (mass P N d).prod (mass Q M l) F ≤ ENNReal.ofReal (C * d.n^(-7 : ℝ))

def Positive (S : Scales) (ρ ζ b₀ : ℝ) : Prop :=
  (∃ C c n₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∃ E, Retain S ρ b₀ P N d C c E) ∧
  (∀ e : ℝ, 0 < e → ∃ Z K : ℝ, 1 ≤ Z ∧ 0 < K ∧
    ∀ w : ℝ, 0 < w → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ n₀ : ℝ, 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∃ F, Rare ρ K d P F ∧ ∀ o ∈ bulk d.n d.T ρ, ∀ ω, (o,ω) ∉ F →
          good (N ω) → (trial d (N ω) o).Quiet →
          Most ρ d.n e fun j => Window S (cap b₀ d.n) (radius j) Z w h (trial d (N ω) o)) ∧
  Lift.{u} S ρ ζ

end Refill

open Refill

def AnchorPositiveCuts : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ c₁ : ℝ, 0 < c₁ → Refill.Diameter.{u} S c₁ →
    ∃ b : ℝ, 0 < b ∧ ∀ b₀ : ℝ, b ≤ b₀ →
    ∀ ρ ζ : ℝ, 0 < ρ → ρ < min (1/2) (2*c₁/3) → 0 < ζ → ζ ≤ ρ →
      Positive.{u} S ρ ζ b₀

end TetrominoDeposition.Sh
