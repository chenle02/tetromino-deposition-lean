/-
Le Chen. The join J4 of M4b, M5, M9 and J3. Off a rare event of the clocks, at most a
fraction ε of the dyadic radii have centres which pass all tests of the count and the failure.
Book, Chapter 16. A lemma of the proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsNestedModelTarget
public import TetrominoDeposition.Exchange.OptionsCountTarget
public import TetrominoDeposition.Exchange.OptionsFailTarget
public import TetrominoDeposition.Exchange.OptionsChildTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales radius indices)

/-- The book's Q_a at the dyadic radii r: times from u-6r to u+6r and sites within D W_r of y,
for the grid point a = (u,y). -/
def cylinders (S : Scales) (D : ℝ) : Boxes (ℤ × ℤ) where
  lo j a := gridTime (radius j) a - 6*radius j
  hi j a := gridTime (radius j) a + 6*radius j
  sites j a := siteWindow (gridSite S (radius j) a) (D*S.W (radius j))

/-- At X the radii of B have centres a with: the count event I has conditional probability at
least 1/2 given the clocks outside Q_a, and for two radii at distance at least d the smaller
cylinder lies in the larger one and I there, with the failure T of the larger one, has
conditional probability at least 1/2 given the clocks outside the smaller one. -/
def Chain (μ : Measure AxisZ) (b : Boxes (ℤ × ℤ)) (d : ℕ) (centres : ℕ → Finset (ℤ × ℤ))
    (I T : ℕ → ℤ × ℤ → Set AxisZ) (B : Finset ℕ) (X : AxisZ) : Prop :=
  ∃ a : ℕ → ℤ × ℤ, ∀ j ∈ B, a j ∈ centres j ∧ X ∈ b.half μ j (a j) (I j (a j)) ∧
    ∀ j' ∈ B, j' + d ≤ j → b.In j' (a j') j (a j) ∧
      X ∈ b.half μ j' (a j') (I j' (a j') ∩ T j (a j))

/-- Order of the constants: the tests G depend on C alone; the tolerance p comes after ε and the
separation ω; the distance d of the radii comes after p; the power κ comes last. The bound is
uniform in the horizon, the offers and the finite sets of centres. The meetings are tested in
intervals of length r/100, as in the book. -/
def ModelCountSupply.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
    let h := Cell.stored N B
    let Q := P.map h
    let μ := Q.prod Q
    ∀ (S : Scales) (v : ℝ → ℝ), S.Physical v → FailTest μ S →
      Count.Estimate.{u} (P.prod P) (Prod.map h h) μ S (v 0) →
      ∀ C D δ e : ℝ, 10 ≤ C → 24 ≤ D → 0 < δ → δ < e →
        ∃ G : ℝ → Count.Centre → Set AxisZ,
          (∀ᶠ r : ℝ in atTop, Count.Tests μ (6*r) (S.W (6*r)) (1/10) (G r)) ∧
          ∀ ε ω : ℝ, 0 < ε → 0 < ω → ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ d : ℕ, 0 < d →
            ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
              ∀ (H : ℝ) (l : Ordered.Offers) (centres : ℕ → Finset (ℤ × ℤ)),
                (∀ᵐ w ∂P.prod P, Count.Reached H (Prod.map h h w) (rewards l)) →
                (∀ j ∈ indices δ e n, ∀ a ∈ centres j,
                  Count.Room H (6*radius j) (countCentre S (radius j) a)) →
                ∃ I T : ℕ → ℤ × ℤ → Set AxisZ,
                  (∀ j a, MeasurableSet (I j a) ∧ MeasurableSet (T j a)) ∧
                  (∀ j ∈ indices δ e n, ∀ a ∈ centres j, let r := radius j
                    (∀ X, RegularAxis X → (X ∈ I j a ↔ X ∈ G r (countCentre S r a) ∧
                      Count.Evidence (v 0) H (6*r) (S.B (6*r)) (S.W (6*r)) C
                        (countCentre S r a) X (rewards l))) ∧
                    ∀ X, RegularAxis X → FiniteSearch X → ∀ i : Bool,
                      ∃ g : ℤ → ℤ → WithBot ℝ,
                        PricesAt H (gridTime r a - 6*r) (12*r) X (rewards l) i g ∧
                        (PriceFail (gridTime r a - 6*r) (12*r) (gridSite S r a) (D*S.W r)
                          ((D-1)*S.W r) (2*p*S.B r) (ω*S.W r) (r/100) (pairPrice g) X →
                            X ∈ T j a)) ∧
                  μ {X | ∃ R ⊆ indices δ e n, ε * ((indices δ e n).card : ℝ) < (R.card : ℝ) ∧
                    Chain μ (cylinders S D) d centres I T R X} ≤ ENNReal.ofReal (K * (n:ℝ)^(-κ))

end TetrominoDeposition.Exchange
