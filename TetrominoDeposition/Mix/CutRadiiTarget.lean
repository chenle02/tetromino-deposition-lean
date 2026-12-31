/-
Le Chen. Second and third statement only: L:mix-cut-radii (regular radii)
and L:mix-cut-rejoin (the two paths after resampling). A regular radius is defined for one
field and one pair of witnesses, and asks for a conditional probability over fresh clocks. The
first lemma has constants and thresholds common to all fractions 0 < α ≤ 1. The second is
deterministic. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Exchange.OptionsFill
public import TetrominoDeposition.Exchange.OptionsFaces
public import TetrominoDeposition.Mix.CutOptionsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count (Rewards Reached Evidence Link whole price)

/-! ### Regular radii

All lengths here are those of the field Y: the radius r is a physical duration, w is the unit of
space and b the unit of cost, in launches. For a fraction α they are r/α, A_r² and A_r/d. The slab
of the field is [0, N]. The cut is at the time t and the site z, and the centre of the cylinder at
the time u and the site y. -/

/-- The two old witnesses at the cut (t, z): one path of each class, of slack at most e, next to z
at the time of the cut, with no common site before it. -/
structure CutPair (N t e : ℝ) (z : ℤ) (Y : AxisZ) (f : Rewards) (p : Bool → History) : Prop where
  slack : ∀ j, Contender (whole N Y) (price f j) e (p j)
  near : ∀ j c, (p j).On none c → time c = t → |((p j).site c : ℝ) - z| ≤ 1
  apart : ∀ c, time c < t → ¬ (p false).MeetsAt (p true) none c

/-- The radius D of the cylinder, in units of w. -/
def cylinderRadius (D₀ B : ℝ) : ℝ := max 30 (max (B + 4) (D₀ + 4))

/-- The sites of the cylinder. -/
def cylinderSites (w D : ℝ) (y : ℤ) : Set ℤ := {x | |(x : ℝ) - y| ≤ D * w}

/-- A layer and a site in the cylinder of half-time 6r, or one site further out. Both layers count
at every time. -/
def NearCylinder (r w D u : ℝ) (y : ℤ) (c : Layer) (x : ℤ) : Prop :=
  IsLayer none c ∧ |time c - u| ≤ 6 * r ∧ |(x : ℝ) - y| ≤ D * w + 1

/-- The two prescribed layers of a witness, at u - 15r and u + 9r. -/
def entryLayer (u r : ℝ) : Layer := before (u - 15 * r)
def leaveLayer (u r : ℝ) : Layer := after (u + 9 * r)

/-- Every point of the cylinder is joined to both prescribed positions of both witnesses, at cost at
most B' b and within B' w of y. -/
def Joined (v r w b D B' u : ℝ) (y : ℤ) (p : Bool → History) (Y : AxisZ) : Prop :=
  ∀ j c x, NearCylinder r w D u y c x →
    Link v b w B' y Y (entryLayer u r) c ((p j).site (entryLayer u r)) x ∧
    Link v b w B' y Y c (leaveLayer u r) x ((p j).site (leaveLayer u r))

/-- A point of the cylinder or a prescribed position of a witness. -/
def Prescribed (r w D u : ℝ) (y : ℤ) (p : Bool → History) (c : Layer) (x : ℤ) : Prop :=
  NearCylinder r w D u y c x ∨
    ∃ j, (c = entryLayer u r ∨ c = leaveLayer u r) ∧ x = (p j).site c

/-- No path between two ordered points of this kind costs less than -B' b, wherever it goes. -/
def NoGain (v r w b D B' u : ℝ) (y : ℤ) (p : Bool → History) (Y : AxisZ) : Prop :=
  ∀ a c x x', a ≤ c → Prescribed r w D u y p a x → Prescribed r w D u y p c x' →
    ∀ q, Endpoints Y none a c x x' q → -(B' * b) ≤ q.cost v

/-- The successful outcome of a resampling. -/
def Refilled (v r w b D B' u : ℝ) (y : ℤ) (p : Bool → History) (Y : AxisZ) : Prop :=
  Joined v r w b D B' u y p Y ∧ NoGain v r w b D B' u y p Y

/-- **A regular radius** for the two witnesses p, with the bounds B and B'. The fresh field is F ω
for the law P. The probability is taken over ω and not under the law of the field: that law lives on
an uncountable product, where the failure can have outer measure one. The motion bound is for the
tolerance η, with the time δ r. -/
structure RegularRadius {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → AxisZ)
    (v N r w b D₀ B B' η δ t u : ℝ) (z y : ℤ) (Y : AxisZ) (f : Rewards)
    (p : Bool → History) : Prop where
  /-- (1) The witnesses stay within B w of the cut through the time distance 55r. -/
  sites : ∀ j c, (p j).On none c → |time c - t| ≤ 55 * r → |((p j).site c : ℝ) - z| ≤ B * w
  /-- (1) So do the costs of their parts, in units of b. -/
  costs : ∀ j a c, (p j).On none a → (p j).On none c → a ≤ c → |time a - t| ≤ 55 * r →
    |time c - t| ≤ 55 * r → |((p j).restrict a c).cost v| ≤ B * b
  /-- (1) The motion of every path of slack at most b that stays within D₀ w through time 8r. -/
  motion : ∀ j q, Contender (whole N Y) (price f j) b q →
    (∀ c, q.On none c → |time c - t| ≤ 8 * r → |(q.site c : ℝ) - z| ≤ D₀ * w) →
    ∀ a c, q.On none a → q.On none c → |time a - t| ≤ 13/2 * r → |time c - t| ≤ 13/2 * r →
      |time a - time c| ≤ δ * r → |(q.site a : ℝ) - q.site c| ≤ η * w
  /-- (2) The connections in the given field. -/
  joined : Joined v r w b (cylinderRadius D₀ B) B' u y p Y
  /-- (3) With fresh clocks in the cylinder they exist, and no path there gains more than B' b, with
  probability at least 9/10. The bound is for the outer measure of the failure. -/
  fresh : P.real {ω | ¬ Refilled v r w b (cylinderRadius D₀ B) B' u y p
    (fillBox (u - 6*r) (u + 6*r) (cylinderSites w (cylinderRadius D₀ B) y) Y (F ω))} ≤ 1/10

/-! ### L:mix-cut-radii -/

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The mesh centre for the sticky radius r and the space unit w: the point of the mesh with the
steps r/8 and ⌈w⌉ that is nearest to (⌊t⌋, z), with t the sticky time of the cut. The time is
rounded in sticky units, so that the number of rounded cuts does not depend on the fraction. The
result is in physical time. -/
def meshTime (r : ℝ) (o : Cut) : ℝ := (round ((⌊X.α * o.1⌋ : ℝ) / (r / 8)) * (r / 8)) / X.α

def meshSite (w : ℝ) (o : Cut) : ℤ := round ((o.2 : ℝ) / (⌈w⌉ : ℝ)) * ⌈w⌉

/-- The sticky radius r is regular at the cut o for the pair p in the field Y. -/
def RegularAt (hor : ℝ) (A : ℝ → ℝ) (D₀ B B' η δ r : ℝ) (l : Ordered.Offers) (o : Cut) (Y : AxisZ)
    (p : Bool → History) : Prop :=
  RegularRadius (X.law.prod X.law) (film X) (rawSpeed X) hor (r / X.α) (A r ^ 2) (A r / X.d) D₀ B
    B' η δ o.1 (meshTime X r o) o.2 (meshSite (A r ^ 2) o) Y (rewards l) p

open scoped Classical in
/-- At every cut of 𝓑, for every pair of witnesses of slack L, all but a fraction ε of the dyadic
radii are regular. The field Y is any regular one that reads the clocks of ω on the slab [0, hor n].
Neither the witnesses nor the property read it elsewhere. -/
def MostRegular (hor : ℕ → ℝ) (A : ℝ → ℝ) (n : ℕ) (l : Ordered.Offers)
    (ρ D₀ ε B B' η δ : ℝ) (ω : S) : Prop :=
  ∀ Y, RegularAxis Y → Shifted (X.N ω) (X.B ω) (hor n).toNNReal Y →
    ∀ o ∈ stickyBulk X hor n ρ, ∀ p : Bool → History,
      CutPair (hor n) o.1 (cutSlack X n) o.2 Y (rewards l) p →
        let R := Variables.indices (1 - ρ/2) (1 - ρ/4) n
        ((R.filter fun j =>
          ¬ RegularAt X (hor n) A D₀ B B' η δ (Variables.radius j) l o Y p).card : ℝ) ≤ ε * R.card

end OneDiagram

/-- **L:mix-cut-radii.** The bounds B and B' come before the tolerance η of the motion, and the time
δ after it. The threshold n₀ comes before the fraction, the clocks, the scale, g, the list and the
offers. One event of probability n^(-J) serves all cuts of 𝓑 and all pairs of witnesses. Both
probabilities are for the clocks of X: the outer one for one sample ω, and the one in a regular
radius for the two independent samples behind the fresh field `film X`. -/
def UniformCutRadii.{v} : Prop :=
  ∀ a b R t₀ : ℝ, PowerRatioWith.{v} a b R t₀ →
    ∀ ρ ζ D₀ ε J : ℝ, 0 < ρ → ρ < 1/2 → 0 < ζ → ζ ≤ ρ → 1 ≤ D₀ → 0 < ε → ε < 1 → 0 < J →
      ∃ B B' : ℝ, 1 ≤ B ∧ 1 ≤ B' ∧ ∀ η : ℝ, 0 < η → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
          ∀ (hor : ℕ → ℝ) (n : ℕ), n₀ ≤ n → X.α * hor n = (n : ℝ) ^ (1 + ζ) →
            ∀ g ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)), ∀ l : Ordered.Offers,
              CutLists 4 (1/4) n (A n ^ 2) g l →
                X.law.real {ω | ¬ MostRegular X hor A n l ρ D₀ ε B B' η δ ω} ≤ (n : ℝ) ^ (-J)

/-- L:mix-cut-radii from the shells (C8) and good radii (C9). -/
def CutRadiiSupply.{v} : Prop :=
  UniformScale.{v} → UniformShell.{v} → UniformShellCount.{v} → UniformGoodRadius.{v} →
    UniformCutRadii.{v}

/-! ### L:mix-cut-rejoin -/

/-- The path q is at the point (c, x) of the cylinder, or one site further out. -/
def Enters (r w D u : ℝ) (y : ℤ) (q : History) (c : Layer) : Prop :=
  q.On none c ∧ NearCylinder r w D u y c (q.site c)

/-- The old path q of slack h, seen in the new field Y', where C b is added to the slack. If q
visits the cylinder there are two new paths. The first has the sites of q up to the first entry,
then stays within C w of y, and has the sites of the witness from u + 9r on. The second has the
sites of the witness up to u - 15r, then stays within C w of y up to the last exit, and has the
sites of q after it. If q avoids the cylinder it stays a path of the new field. -/
def KeepsSide (N r w b D C u : ℝ) (y : ℤ) (f : Rewards) (p : Bool → History) (Y' : AxisZ) (j : Bool)
    (h : ℝ) (q : History) : Prop :=
  let New := Contender (whole N Y') (price f j) (h + C * b)
  let Near := fun (q' : History) (c : Layer) => |(q'.site c : ℝ) - y| ≤ C * w
  ((∃ c, Enters r w D u y q c) →
    (∃ q', New q' ∧ ∀ c, q.On none c →
      ((∀ c' ≤ c, ¬ Enters r w D u y q c') → q'.site c = q.site c) ∧
      ((∃ c' ≤ c, Enters r w D u y q c') → c ≤ leaveLayer u r → Near q' c) ∧
      (leaveLayer u r ≤ c → q'.site c = (p j).site c)) ∧
    ∃ q', New q' ∧ ∀ c, q.On none c →
      ((∀ c', c ≤ c' → ¬ Enters r w D u y q c') → q'.site c = q.site c) ∧
      ((∃ c', c ≤ c' ∧ Enters r w D u y q c') → entryLayer u r ≤ c → Near q' c) ∧
      (c ≤ entryLayer u r → q'.site c = (p j).site c)) ∧
  ((∀ c, ¬ Enters r w D u y q c) → New q)

/-- **L:mix-cut-rejoin.** Y is the old field with a regular radius r at the cut (t, z), and Y' is a
field with the same clocks off the cylinder and with a successful outcome in it. The units at the
radius 6r are w₆ and b₆. Then the event E of L:mix-a62 holds in Y' at the centre (u - 3r, y) and the
scale 6r with C = 20 (1 + B + B'), and every old path keeps either side. The statement is
deterministic and has no fraction in it. The coincident times that the book excludes are the last
hypothesis. -/
def CutRejoin.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → AxisZ)
    (v N r w b w₆ b₆ D₀ B B' η δ t u e : ℝ) (z y : ℤ) (Y Y' : AxisZ)
    (f : Rewards) (p : Bool → History),
    0 < r → 1 ≤ w → 0 < b → w ≤ w₆ → w₆ ≤ 6 * w → b ≤ b₆ → 1 ≤ D₀ → 1 ≤ B → 1 ≤ B' →
    |u - t| ≤ r / 8 → |(y : ℝ) - z| ≤ w → 0 ≤ u - 51 * r → u + 45 * r ≤ N →
    RegularAxis Y → RegularAxis Y' → Reached N Y f → Reached N Y' f →
    e ≤ b → CutPair N t e z Y f p →
    RegularRadius P F v N r w b D₀ B B' η δ t u z y Y f p →
    let D := cylinderRadius D₀ B
    AgreeOff (u - 6*r) (u + 6*r) (cylinderSites w D y) Y Y' →
    Refilled v r w b D B' u y p Y' →
    (∀ T ∈ ({u - 15*r, u - 6*r, u + 6*r, u + 9*r} : Set ℝ), ∀ m,
      ¬ Launch Y T m ∧ ¬ Launch Y' T m) →
    let C := 20 * (1 + B + B')
    Evidence v N (6*r) b₆ w₆ C (u - 3*r, (y : ℝ)) Y' f ∧
      ∀ j h q, Contender (whole N Y) (price f j) h q → KeepsSide N r w b D C u y f p Y' j h q

end TetrominoDeposition.Mix
