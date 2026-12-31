/-
Le Chen. Prescribing the costs along one or two lines (P:tt-lines). Book, Chapter 16.
Statement only.
-/
module

public import TetrominoDeposition.Shells.CostsTarget
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Graphical (Counts)
open Variables (Scales)
open Diameter (Region)

/-- The regular records. A law of the clocks is a measure on this type. On AxisZ
itself regularity holds almost surely for no law, as a measurable set of records
reads countably many times. -/
abbrev Clock := {X : AxisZ // RegularAxis X}

/-- The same launches in the closed region. -/
def Agree (Q : Region) (X Y : AxisZ) : Prop :=
  ∀ t ∈ Icc Q.lo Q.hi, ∀ z : Tag, z.1 ∈ Q.sites → (Launch X t z ↔ Launch Y t z)

/-- The same launches off the region. -/
def AgreeOff (Q : Region) (X Y : AxisZ) : Prop :=
  ∀ t, ∀ z : Tag, ¬ (t ∈ Icc Q.lo Q.hi ∧ z.1 ∈ Q.sites) → (Launch X t z ↔ Launch Y t z)

/-- Systems with the ordinary marginal law μ which share their clocks on Q. These
clocks are independent of all the exteriors together. No other condition is made
on the joint law of the exteriors. -/
structure Coupled {ι : Type} (Θ : Measure (ι → Clock)) (μ : Measure AxisZ) (Q : Region) :
    Prop where
  marginal : ∀ i, Θ.map (fun Z => (Z i).1) = μ
  split : ∃ (θ : Measure Clock) (_ : IsProbabilityMeasure θ) (Y : Type)
    (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
    (J : Clock × Y → ι → Clock) (E : Y → ι → Clock), θ.map Subtype.val = μ ∧
      Measurable J ∧ Measurable E ∧ (θ.prod ν).map J = Θ ∧
      ∀ᵐ w ∂θ.prod ν, ∀ i, Agree Q (J w i).1 w.1.1 ∧ AgreeOff Q (J w i).1 (E w.2 i).1

/-- The change of X only adds the launches N, at times without old launches. -/
def Adds (N : Set (ℝ × Tag)) (X Y : Clock) : Prop :=
  (∀ p ∈ N, ∀ z, ¬ Launch X.1 p.1 z) ∧
    ∀ t z, Launch Y.1 t z ↔ Launch X.1 t z ∨ (t,z) ∈ N

/-- A change with finitely many added points pts in Q, at different times. They are
found from the clocks of Q and the independent randomness x alone. The clauses hold for
every X and x: the change adds the points, or it does nothing when one of them has the
time of a launch of X. -/
structure Change (Q : Region) {V : Type} [MeasurableSpace V]
    (pts : Clock → V → Set (ℝ × Tag)) (c : Clock → V → Clock) : Prop where
  meas : Measurable (uncurry c)
  reads : ∀ X Y : Clock, Agree Q X.1 Y.1 → ∀ x, pts X x = pts Y x
  inside : ∀ X x, (pts X x).Finite ∧ ∀ p ∈ pts X x, p.1 ∈ Ioo Q.lo Q.hi ∧ p.2.1 ∈ Q.sites
  distinct : ∀ X x, ∀ p ∈ pts X x, ∀ q ∈ pts X x, p.1 = q.1 → p = q
  adds : ∀ X x, (∀ p ∈ pts X x, ∀ z, ¬ Launch X.1 p.1 z) → Adds (pts X x) X (c X x)
  stays : ∀ X x, (∃ p ∈ pts X x, ∃ z, Launch X.1 p.1 z) → c X x = X

/-- One line and its offset: the positions at the two faces of the strip, in units
W_r, and ω, in units b(r). -/
abbrev Datum := ℝ × ℝ × ℝ

/-- The position at scaled time s in a strip of scaled duration d. -/
def Datum.at (l : Datum) (d s : ℝ) : ℝ := l.1+(l.2.1-l.1)*(s/d)

/-- One or two lines in [-D,D] of slopes at most D, in order with separation δ. -/
def Allowed (D δ d : ℝ) {k : ℕ} (l : Fin k → Datum) : Prop :=
  (∀ i, |(l i).1| ≤ D ∧ |(l i).2.1| ≤ D ∧ |(l i).2.1-(l i).1| ≤ D*d ∧ |(l i).2.2| ≤ D) ∧
  ∀ i j, i < j → (l i).1+δ ≤ (l j).1 ∧ (l i).2.1+δ ≤ (l j).2.1

/-- On all its layers p is within e of the line, in units W_r. -/
def Near (S : Scales) (a r d e : ℝ) (l : Datum) (p : History) : Prop :=
  ∀ b, p.On none b → |(p.site b:ℝ)/S.W r-l.at d ((time b-a)/r)| ≤ e

/-- Conclusion 1: a crossing between the rounded ends, in the changed clocks X. -/
def Follows (S : Scales) (v a r d e s : ℝ) (l : Datum) (X : AxisZ) : Prop :=
  ∃ p : History, p.Across X none (before a) (before (a+d*r)) ∧
    p.start = round (S.W r*l.1) ∧ p.finish = round (S.W r*l.2.1) ∧
    Near S a r d e l p ∧ p.cost v ≤ (-s+l.2.2+e)*S.B r

/-- Conclusion 2: a segment that uses an added launch, also by a stay, and has cost at
most (-s+H) b(r) takes nearly the whole strip, near one line, at nearly full cost. -/
def Single (S : Scales) (v a r d e s H : ℝ) {k : ℕ} (l : Fin k → Datum)
    (N : Set (ℝ × Tag)) (X : AxisZ) : Prop :=
  ∀ p : History, p.Valid X none → before a ≤ p.first → p.last ≤ after (a+d*r) →
    (∃ q ∈ N, p.Uses q.1 q.2) → p.cost v ≤ (-s+H)*S.B r →
      time p.first ≤ a+e*r ∧ a+(d-e)*r ≤ time p.last ∧
        ∃ i, Near S a r d e (l i) p ∧ (-s+(l i).2.2-e)*S.B r ≤ p.cost v

/-- P:tt-lines. The strip is [a,a+dr] and the common sites are |i| ≤ (D+1) W_r, in
coordinates about the cut. The constants C and r₀ and the saving s come before the
place a of the strip, the change before the coupling, and the input event G before
the lines. The set A of successes is measurable in the clocks, the lines, the offsets
and the randomness together. -/
def Prescribed (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ d : ℝ, d = 1 ∨ d = 1/2 → ∀ D δ H e η : ℝ, 2 ≤ D → 0 < δ → δ < 1 → D+1 < H →
    0 < e → e < δ/20 → 0 < η → η < 1 →
  ∃ C r₀ : ℝ, 1 ≤ C ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∃ s : ℝ, 10*H ≤ s ∧ s ≤ C ∧
  ∀ a : ℝ, let Q := Region.mk a (a+d*r) (siteWindow 0 ((D+1)*S.W r))
    ∃ (V : Type) (_ : MeasurableSpace V) (ρ : Measure V) (_ : IsProbabilityMeasure ρ)
      (pts : Clock → V → Set (ℝ × Tag)) (c : Clock → V → Clock), Change Q pts c ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ Q →
      (∀ᵐ w ∂Θ.prod ρ, ∀ i, Adds (pts (w.1 i) w.2) (w.1 i) (c (w.1 i) w.2)) ∧
      (Θ.prod ρ).map (fun w i => c (w.1 i) w.2) ≤ ENNReal.ofReal C • Θ ∧
      ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
        (∀ Z Z', (∀ i, Agree (Region.mk a (a+d*r) univ) (Z i).1 (Z' i).1) →
          (Z ∈ G ↔ Z' ∈ G)) ∧
        ∀ k : ℕ, k = 1 ∨ k = 2 →
          ∃ A : Set ((ι → Clock) × (Fin k → Datum) × V), MeasurableSet A ∧
            (∀ w ∈ A, ∀ i, let X := (c (w.1 i) w.2.2).1
              (∀ j, Follows S v a r d e s (w.2.1 j) X) ∧
              Single S v a r d e s H w.2.1 (pts (w.1 i) w.2.2) X) ∧
            ∀ᵐ Z ∂Θ, Z ∈ G → ∀ l : Fin k → Datum, Allowed D δ d l →
              1/C ≤ ρ.real {x | (Z,l,x) ∈ A}

/-- X09. The inputs are P:tt-cost with its measurable local event (H08) and the first
event of P:tt-force (H11), for the same clocks, velocity and scale. -/
def LinesSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let R := P.prod P
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Costs.SlabCosts R f S v →
        Diameter.ConfinedGain (R.map f) S (v 0) → Prescribed (R.map f) S (v 0)

end TetrominoDeposition.Shells.Lines
