/-
Le Chen. T:sh-order. Book units for the family in P:sh-bar-exchange. Book, Chapter 20.
Statement only.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Gaussian.FlatMixedTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh

open Graphical

universe u

/-- Convert only the real offers. The singleton still has offer zero. -/
def uprightOffers (l : Ordered.Offers) : Ordered.Offers :=
  { l with offer := fun i => 4 * l.offer i }

/-- The price gain and the price differential both change units. The
two insertion indicators and the port's counted pairs keep their values. -/
def uprightFamily {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts)
    (B : ℝ → ℝ) (ζ a : ℝ) (G : Set Ω) : Exchange.Family Ω :=
  let F := Bar.barFamily N (fun n => (B n)^2) ζ a G
  { F with sample := fun n l =>
      let s := F.sample n (uprightOffers l)
      { s with
        price := fun o ω => s.price o ω / 16
        capped := fun L o ω => s.capped (4 * L) o ω / 16 } }

namespace Upright

/-- A vacancy is still a vacancy after conversion. -/
def quarter (x : WithBot ℝ) : WithBot ℝ := x.map (fun r => r / 4)

/-- Arrivals, continuation and whole-horizon optima in book units. -/
structure CutData where
  left : ℤ → WithBot ℝ
  right : ℤ → WithBot ℝ
  cont : ℤ → WithBot ℝ
  M : ℝ
  J : ℝ

/-- Use the given offers on normalized passage values, before taking
the left maximum. The time r here is physical clock time N minus age. -/
def cutData (n : Counts) (r H : Time) (l : Ordered.Offers) : CutData where
  left := fun y => Finset.univ.sup fun i : Fin l.size =>
    (↑(l.offer i) : WithBot ℝ) + quarter (Bar.pval n Bar.edgeMarks r H y (l.site i))
  right := fun y => quarter (Bar.pval n Bar.edgeMarks r H y l.j)
  cont := fun y => quarter (Bar.hMax n Bar.edgeMarks r y)
  M := WithBot.unbotD 0 (Finset.univ.sup fun i : Fin l.size =>
    (↑(l.offer i) : WithBot ℝ) + quarter (Bar.sMax n Bar.edgeMarks H (l.site i)))
  J := (quarter (Bar.sMax n Bar.edgeMarks H l.j)).unbotD 0

namespace CutData

variable (D : CutData)

def arrival (b : ℝ) (y : ℤ) := max (D.left y) (D.right y + (b : WithBot ℝ))

def labelAt (b : ℝ) (y : ℤ) : Option Bool :=
  if D.arrival b y = ⊥ then none
  else if D.left y < D.right y + (b : WithBot ℝ) then some false else some true

/-- The hat acts on the updated labels. -/
def updated (j : ℤ) (b : ℝ) : ℝ :=
  let F := Bar.launchArr 1 (3/4) j (D.arrival b)
  let lab := Bar.launchLab (3/4) j (D.arrival b) (D.labelAt b)
  WithBot.unbotD 0 (sSup (range fun y => Exchange.PriceSample.shiftArr F lab y + D.cont y))

def u (z : ℤ) (b : ℝ) := (D.arrival b z).unbotD 0
def w (z : ℤ) (b : ℝ) := (D.arrival b (z+1)).unbotD 0

def prices (z : ℤ) : Set ℝ :=
  {b | D.right z + (b : WithBot ℝ) < D.left z ∧
    D.left (z+1) < D.right (z+1) + (b : WithBot ℝ) ∧
    D.u z b + 3/4 ≠ D.w z b ∧ D.w z b + 3/4 ≠ D.u z b}

/-- E:sh-bar-price-I7a. The Boolean distinguishes the two launch sites.
For false use z, for true use z+1. Return the missing site and reward. -/
def vacancy (z : ℤ) (b : ℝ) (second : Bool) : ℤ × ℝ :=
  let u := D.u z b
  let w := D.w z b
  if second then (if w + 3/4 > u then z-1 else z, min u (w + 3/4))
  else (if u + 3/4 > w then z+1 else z, min (u + 3/4) w)

def gain (z : ℤ) (b : ℝ) (second : Bool) (cap : Option ℝ) : ℝ :=
  let cq := D.vacancy z b second
  let V := cq.2 + (D.cont cq.1).unbotD 0
  let G := D.updated (if second then z+1 else z) b
  match cap with
  | none => max (V-G) 0
  | some L => min L (max (V - max G (max D.M (D.J+b) - L)) 0)

def density (z : ℤ) (b : ℝ) : ℝ :=
  D.gain z b false none + D.gain z b true none

def clipped (z : ℤ) (L b : ℝ) : ℝ :=
  if |b - (D.M - D.J)| ≤ L then
    D.gain z b false (some L) + D.gain z b true (some L)
  else 0

def X (z : ℤ) : ℝ := ∫ b in D.prices z, D.density z b
def XL (z : ℤ) (L : ℝ) : ℝ := ∫ b in D.prices z, D.clipped z L b

end CutData

/-- Conversion at every physical horizon, before integrating in age or
averaging over clocks. The price and each gain have one factor of four. -/
def PriceUnits : Prop :=
  ∀ n : Counts, good n → ∀ r H : Time, r ≤ H → ∀ (l : Ordered.Offers) (o : Exchange.Cut),
    let m := Bar.edgeMarks
    let A := uprightOffers l
    let D := cutData n r H l
    Bar.deltaVal n m H A = 4 * (D.M - D.J) ∧
    (∀ b, (4 * b ∈ Bar.priceSet Bar.move n m r H A o ↔ b ∈ D.prices o.2) ∧
      (b ∈ D.prices o.2 →
        Bar.priceInt Bar.stay Bar.move n m r H A o (4*b) = 4 * D.density o.2 b ∧
        ∀ L : ℝ, 0 < L →
          Bar.cappedInt Bar.stay Bar.move n m r H A o (4*L) (4*b) = 4 * D.clipped o.2 L b)) ∧
    (∫ b in Bar.priceSet Bar.move n m r H A o, Bar.priceInt Bar.stay Bar.move n m r H A o b) /
      16 = D.X o.2 ∧
    ∀ L : ℝ, 0 < L →
      (∫ b in Bar.priceSet Bar.move n m r H A o,
        Bar.cappedInt Bar.stay Bar.move n m r H A o (4*L) b) / 16 = D.XL o.2 L

/-- The domain here is the port's allowed experiment at j. The same
list and the same flat profile are used in the two squared gaps. -/
def AllowedPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (F : Exchange.Family Ω) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
    A ⊆ Finset.Icc (-(n : ℤ)) 0 → A.max' hA = 0 → 0 < j → j ≤ (n : ℤ) →
    (Gaussian.FlatSide.experiment A hA f j).allowed n (F.W n) F.g →
    let S := fun ω i =>
      Cell.scoreFromZero N (fun _ => Bar.edgeMarks) .output 0 i (F.N n).toNNReal ω / 4
    let L := fun ω => Gaussian.offered A hA f (S ω)
    ∫ o, ∫ ω, (F.sample n (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂F.ν n =
      (1/2 : ℝ) * ((∫ ω, (L ω - S ω (j+1)) ^ 2 ∂P) - ∫ ω, (L ω - S ω j) ^ 2 ∂P)

/-- Regularity at every size, the price identity for the flat experiment
and the meeting identity for all allowed lists at all large sizes. -/
def FamilyLaws : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : ℝ → ℝ) (ζ a : ℝ) (G : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ G →
    let F := uprightFamily N B ζ a G
    (∀ n l, (F.sample n l).Regular) ∧ AllowedPrice P N F ∧ F.MeetingIdentity P

end Upright

structure UprightFamily.{v} : Prop where
  allowed : ∀ (l : Ordered.Offers) n W a, (uprightOffers l).allowed n W a ↔ l.allowed n W a
  priceUnits : Upright.PriceUnits
  laws : Upright.FamilyLaws.{v}

end TetrominoDeposition.Sh
