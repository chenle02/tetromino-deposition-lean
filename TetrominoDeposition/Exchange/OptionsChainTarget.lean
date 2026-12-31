/-
Le Chen. The join J5c. Failures at regular radii of one cut give the chain of J4. The
first statement collects what holds almost surely after new clocks in the cylinders; the
second one is for one system. Book, Chapter 16. Lemmas of the proof of P:tt-many, not
statements.
-/
module

public import TetrominoDeposition.Exchange.OptionsCutsTarget
public import TetrominoDeposition.Exchange.OptionsPassTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Copies)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Count
open Shells.Variables

/-- Y with new clocks in the cylinder of the grid point a at the radius with index j. -/
def renew (S : Scales) (D : ℝ) (j : ℕ) (a : ℤ × ℤ) (Y y : AxisZ) : AxisZ :=
  fillBox ((cylinders S D).lo j a) ((cylinders S D).hi j a) ((cylinders S D).sites j a) Y y

/-- What J5a and J5b ask of one system: it is regular with finite searches and attained maxima,
no launch is at the entrance of the count, and it can be seen from the centre of the count. -/
structure Calm (S : Scales) (H : ℝ) (l : Ordered.Offers) (j : ℕ) (a : ℤ × ℤ) (Y : AxisZ) :
    Prop where
  regular : RegularAxis Y
  search : FiniteSearch Y
  reached : Reached H Y (rewards l)
  quiet : ∀ w, ¬ Launch Y (gridTime (radius j) a - 15*radius j) w
  seen : ∃ X, RegularAxis X ∧
    SeenFrom (gridTime (radius j) a - 3*radius j) (gridSite S (radius j) a) X Y

/-- Y is calm, and so are almost all its fillings. A filling agrees with Y off the cylinder, and
passes a test of the count at a exactly if the new clocks do. -/
def Decent (ρ : Measure Film) (S : Scales) (D H : ℝ) (l : Ordered.Offers)
    (G : ℝ → Centre → Set AxisZ) (Y : AxisZ) : Prop :=
  ∀ j a, S.t₀ ≤ radius j → Calm S H l j a Y ∧ ∀ᵐ y ∂ρ.prod ρ,
    Calm S H l j a (renew S D j a Y (axis y)) ∧
    AgreeOff ((cylinders S D).lo j a) ((cylinders S D).hi j a) ((cylinders S D).sites j a) Y
      (renew S D j a Y (axis y)) ∧
    ((Common.box (countCentre S (radius j) a).1 (countCentre S (radius j) a).2 (6*radius j)
        (S.W (6*radius j))).Local (fun X => X ∈ G (radius j) (countCentre S (radius j) a)) →
      (renew S D j a Y (axis y) ∈ G (radius j) (countCentre S (radius j) a) ↔
        axis y ∈ G (radius j) (countCentre S (radius j) a)))

def DecentSupply : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags → ∀ (S : Scales) (f : ℝ → ℝ) (D H : ℝ) (l : Ordered.Offers)
      (G : ℝ → Centre → Set AxisZ), S.Physical f → 24 ≤ D →
      (∀ᵐ x ∂ρ.prod ρ, Reached H (axis x) (rewards l)) → ∀ᵐ x ∂ρ.prod ρ, Decent ρ S D H l G (axis x)

/-- The failure of `FailureSupply` at the true cut t₁, with one bound ξ b for the slack
in both cases. -/
def FailsAt (l : Ordered.Offers) (H r W b D₀ ξ w t₁ : ℝ) (x : ℤ) (Y : AxisZ) : Prop :=
  ∃ (i : Bool) (p q : History) (e : ℝ), e ≤ ξ*b ∧
    Contender (whole H Y) (price (rewards l) i) e p ∧
    Contender (whole H Y) (price (rewards l) i) e q ∧
    StaysIn (t₁-8*r) (16*r) x (D₀*W) p ∧ StaysIn (t₁-8*r) (16*r) x (D₀*W) q ∧
    ((∃ z : ℝ, t₁-4*r ≤ z ∧ z+r/16 ≤ t₁+4*r ∧
        ∀ c, time c ∈ Ioo z (z+r/16) → ¬ p.MeetsAt q none c) ∨
      ∃ c, p.On none c ∧ q.On none c ∧ time c = t₁ ∧ w*W/10 < |(p.site c:ℝ) - q.site c|)

/-- The constants D of the cylinders and C₁ of the count come first, then ξ and w, then the
distance d of the radii. The events I and T are those of `ModelCountSupply` with ε left out, for
the separation w/20. The set R has the radii at which Y is sound, before and after new clocks,
and at which two paths fail. -/
def ChainSupply : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    let μ := (ρ.map half).prod (ρ.map half)
    ∀ (S : Scales) (f : ℝ → ℝ) (v ρ₀ δ e P : ℝ) (U : Readers) (Gₛ : ℝ → Set Copies),
      S.Physical f → 0 < δ → δ < e → PathBounds S.B v U Gₛ ρ₀ δ e P →
      ∀ Z D₀ : ℝ, 1 ≤ Z → 1 ≤ D₀ → ∃ D C₁ : ℝ, 24 ≤ D ∧ 10 ≤ C₁ ∧
        ∀ ξ w : ℝ, 0 < ξ → ξ ≤ 1 → 0 < w → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
          ∀ (Dₛ H h t t₁ : ℝ) (x : ℤ) (l : Ordered.Offers) (G : ℝ → Centre → Set AxisZ)
            (centres : ℕ → Finset (ℤ × ℤ)) (I T : ℕ → ℤ × ℤ → Set AxisZ) (Y : AxisZ)
            (p : Bool → History), 1 ≤ Dₛ → |t₁-t| ≤ 1 → 0 ≤ h →
            (∀ j ∈ indices δ e n, h ≤ S.B (radius j) ∧ Within l H ((n:ℝ)^P) (radius j) t x ∧
              nearest S (radius j) t x ∈ centres j ∧
              Tests μ (6*radius j) (S.W (6*radius j)) (1/10) (G (radius j))) →
            (∀ j a, MeasurableSet (I j a) ∧ MeasurableSet (T j a)) →
            (∀ j ∈ indices δ e n, ∀ a ∈ centres j, let r := radius j
              (∀ X, RegularAxis X → (X ∈ I j a ↔ X ∈ G r (countCentre S r a) ∧
                Evidence v H (6*r) (S.B (6*r)) (S.W (6*r)) C₁ (countCentre S r a) X
                  (rewards l))) ∧
              ∀ X, RegularAxis X → FiniteSearch X → ∀ i : Bool, ∃ g : ℤ → ℤ → WithBot ℝ,
                PricesAt H (gridTime r a - 6*r) (12*r) X (rewards l) i g ∧
                (PriceFail (gridTime r a - 6*r) (12*r) (gridSite S r a) (D*S.W r) ((D-1)*S.W r)
                  (2*ξ*S.B r) (w/20*S.W r) (r/100) (pairPrice g) X → X ∈ T j a)) →
            Decent ρ S D H l G Y → Witnesses l H h t₁ x Y p →
            ∀ R ⊆ indices δ e n, (∀ j ∈ R,
              Sound U (Gₛ Dₛ) ρ₀ Z Dₛ j t x Y ∧
              (ρ.prod ρ) {y | ¬ Sound U (Gₛ Dₛ) ρ₀ Z Dₛ j t x
                (renew S D j (nearest S (radius j) t x) Y (axis y))} ≤ ENNReal.ofReal (1/10) ∧
              FailsAt l H (radius j) (S.W (radius j)) (S.B (radius j)) D₀ ξ w t₁ x Y) →
            Chain μ (cylinders S D) d centres I T R Y

end TetrominoDeposition.Exchange
