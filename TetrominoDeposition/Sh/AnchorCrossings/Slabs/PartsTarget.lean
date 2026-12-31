/-
Le Chen. D1, three inputs of the prescribed-endpoint comparison. Book, Chapter 20. These
specialize the one-scale joins, uniform tilts and upper bin bounds to the anchor reward.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.PartsTarget
public import TetrominoDeposition.Shells.Dual.Lemmas
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Slab

open Graphical Shells
open Cell (AxisZ)
open Variables (Scales kappa)
open Refill (cost)

universe u

/-- Every ordinary decision earns one, including either move. -/
def Link (X : AxisZ) (v : ℝ) (a b : Layer) (x y : ℤ) (K : ℝ) : Prop :=
  ∃ p : History, p.Across X none a b ∧ p.start = x ∧ p.finish = y ∧ cost v p ≤ K

/-- Work on the original samples until a measurable slab event is built.
The raw path failures below use outer measure. -/
def OnClocks (A : ∀ {W : Type u} [MeasurableSpace W], Measure W → (W → AxisZ) →
    Scales → (ℝ → ℝ) → Prop) : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      A (P.prod P) (Prod.map f f) S g

variable {W : Type u} [MeasurableSpace W]

/-- III.1, the one-scale join. The two cuts may use either layer. -/
def ShortAt (P : Measure W) (f : W → AxisZ) (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
    ∀ e z u t : ℝ, 1 ≤ u → C * u^k ≤ t →
      P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
        e ≤ time a → time b ≤ e + D*t → t/2 ≤ time b - time a → time b - time a ≤ 2*t →
        |(x:ℝ)-z| ≤ D*S.B t^2 → |(y:ℝ)-z| ≤ D*S.B t^2 →
        Link (f w) (g 0) a b x y (C*S.B t*u^k)} ≤ C * Real.exp (-u)

/-- III.2, an upper bound on the tilted score, with the final site free.
The threshold on r does not depend on the number K of units. -/
def TiltAt (P : Measure W) (f : W → AxisZ) (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ D P₀ ξ : ℝ, 0 < D → 0 < P₀ → 0 < ξ → ∃ C c K₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ K r e z p : ℝ, K₀ ≤ K → r₀ ≤ r → |p| ≤ P₀ →
      P.real {w | ¬ ∀ (a b : Layer) (q : History),
        IsLayer none a → IsLayer none b → time a = e → time b = e + K*r →
        q.Across (f w) none a b → |(q.start:ℝ)-z| ≤ D*K*S.B r^2 →
        p*q.displacement/S.B r - cost (g 0) q ≤
          K*r*kappa g (p/S.B r) + ξ*K*S.B r} ≤ C * Real.exp (-(c*K))

/-- III.2, upper cost for two prescribed bins at one fixed pair of times.
Only the centres enter the displacement cutoff. -/
def UpperAt (P : Measure W) (f : W → AxisZ) (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ D ξ : ℝ, 0 < D → 0 < ξ →
    ∃ C c ν K₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ K₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ K r e z₁ z₂ : ℝ, K₀ ≤ K → r₀ ≤ r → |z₁-z₂| ≤ D*K*S.B r^2 →
        P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ),
          IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
          |(x:ℝ)-z₁| ≤ S.B r^2 → |(y:ℝ)-z₂| ≤ S.B r^2 →
          Link (f w) (g 0) a b x y
            (K*r*Dual.phi g (((y:ℝ)-x)/(K*r))+ξ*K*S.B r)} ≤ C*Real.exp (-(c*K^ν))

def ShortJoin : Prop := OnClocks.{u} @ShortAt
def TiltBound : Prop := OnClocks.{u} @TiltAt
def UpperBins : Prop := OnClocks.{u} @UpperAt

/-- The full variable-duration estimate, its margin, the reader and the steep bound remain to prove. -/
def FromInputs : Prop :=
  ShortJoin.{u} → TiltBound.{u} → UpperBins.{u} → Parts.Slabs.{u}

end TetrominoDeposition.Sh.Crossing.Slab
