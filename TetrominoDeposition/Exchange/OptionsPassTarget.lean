/-
Le Chen. The join J5, for one cut and fixed systems. J5a: at a regular radius the two
witnesses at the cut are seen by the count after new clocks in the cylinder. J5b: a failure at
a larger radius is still a failure of the test there, after new clocks in a smaller cylinder.
The time t is the rounded cut, which alone fixes the cylinders and the estimates; the paths
are tested at the true cut t₁, within r/16 of t. Book, Chapter 16. Lemmas of the proof of
P:tt-many, not statements.
-/
module

public import TetrominoDeposition.Exchange.OptionsCentres
public import TetrominoDeposition.Exchange.OptionsRegularTarget
public import TetrominoDeposition.Exchange.OptionsChildTarget
public import TetrominoDeposition.Exchange.OptionsFaces

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables (Scales LongPaths)

/-- The grid time and the grid site nearest to the cut (t,x) at the radius r. -/
def gridCutTime (S : Scales) (r t : ℝ) (x : ℤ) : ℝ := gridTime r (nearest S r t x)
def gridCutSite (S : Scales) (r t : ℝ) (x : ℤ) : ℤ := gridSite S r (nearest S r t x)

/-- The estimates of `RegularSupply` at the centre of the count, for the system X. -/
def Joined (S : Scales) (v K C r t : ℝ) (x : ℤ) (X : AxisZ) : Prop :=
  ∃ X₁, SeenFrom (gridCutTime S r t x - 3*r) (gridCutSite S r t x) X₁ X ∧
    Scale v (6*r) (S.W (6*r)) (S.B (6*r)) K C X₁

/-- The estimates for long paths at the cut. -/
def Long (S : Scales) (v K₀ Λ δ η M r t : ℝ) (x : ℤ) (X : AxisZ) : Prop :=
  ∃ X₀, SeenFrom t x X₀ X ∧ LongPaths X₀ none v r (S.W r) (S.B r) 52 K₀ Λ δ η M

/-- The horizon and the sites of the offers are within M of the cut, which lies in the bulk. -/
structure Within (l : Ordered.Offers) (N M r t : ℝ) (x : ℤ) : Prop where
  horizon : N ≤ M
  offers : ∀ k, |(l.site k:ℝ)-x| ≤ M
  single : |(l.j:ℝ)-x| ≤ M
  low : 60*r ≤ t
  high : t + 60*r ≤ N

/-- The two paths of `PathsAt.slab`, of slack h. -/
structure Witnesses (l : Ordered.Offers) (N h t : ℝ) (x : ℤ) (X : AxisZ) (p : Bool → History) :
    Prop where
  near : ∀ j, Contender (whole N X) (price (rewards l) j) h (p j)
  list : (p true).site (before t) = x
  one : (p false).site (before t) = x+1
  apart : ∀ c, IsLayer none c → before 0 ≤ c → c ≤ before t → (p false).site c ≠ (p true).site c

/-- J5a. New clocks in the cylinder at r, and the estimates at r before and after. The slack h
is at most b(r). The constant C₁ of the count is chosen after C and Λ. -/
def EvidenceSupply : Prop :=
  ∀ (S : Scales) (f : ℝ → ℝ) (v K K₀ C C₁ Λ δ η D N M h r t t₁ : ℝ) (x : ℤ) (l : Ordered.Offers)
    (X Y : AxisZ) (p : Bool → History),
    S.Physical f → S.t₀ ≤ r → 1 ≤ S.W r → 1 ≤ K₀ → 0 ≤ C → 0 ≤ Λ → 1 ≤ D → D+1 ≤ K → Λ+2 ≤ K →
    Λ+2 ≤ C₁ → 6*C+2 ≤ C₁ → 0 ≤ h → h ≤ S.B r → Within l N M r t x → |t₁-t| ≤ r/16 →
    Cutting X → Cutting Y → Joined S v K C r t x X → Joined S v K C r t x Y →
    Long S v K₀ Λ δ η M r t x X → Witnesses l N h t₁ x X p → Reached N X (rewards l) →
    Reached N Y (rewards l) → (∀ w, ¬ Launch Y (gridCutTime S r t x - 15*r) w) →
    let u := gridCutTime S r t x
    let y := gridCutSite S r t x
    AgreeOff (u-6*r) (u+6*r) (siteWindow y (D*S.W r)) X Y →
      Evidence v N (6*r) (S.B (6*r)) (S.W (6*r)) C₁ (u-3*r,(y:ℝ)) Y (rewards l) ∧
      ∃ (L R : Bool → History) (i k : Bool → ℤ) (s s' : Bool → ℝ),
        Replaced v N (6*r) (S.W (6*r)) K (Λ+2) C D (h + C*S.B (6*r)) (S.B (6*r))
          (u-3*r) (u-6*r) (u+6*r) y (siteWindow y (D*S.W r)) X Y (rewards l) L R i k s s' ∧
        ∀ j c, ((L j).On none c → (p j).On none c ∧ (L j).site c = (p j).site c) ∧
          ((R j).On none c → (p j).On none c ∧ (R j).site c = (p j).site c)

/-- J5b. The paths p and q fail at the radius r in the system X, as in `FailureSupply`. The
clocks of Y are new in the cylinder at the smaller radius r'. Then the test at r fails in Y,
with the tolerance 2 ξ. For the separation the distance ω of the test leaves room for the
modulus η. -/
def VisibleSupply : Prop :=
  ∀ (S : Scales) (f : ℝ → ℝ) (v K K₀ C C' Λ δ η D D₀ N M h ξ ω w r r' t t₁ : ℝ) (x : ℤ)
    (l : Ordered.Offers) (X Y : AxisZ) (L R : Bool → History) (i k : Bool → ℤ) (s s' : Bool → ℝ),
    S.Physical f → S.t₀ ≤ r' → 1 ≤ S.W r' → 1 ≤ D₀ → D₀ ≤ K₀ → 0 ≤ C → 0 ≤ η → 0 < ω →
    0 < ξ → ξ ≤ 1 → 4 ≤ D → D₀+2 ≤ D → Within l N M r t x →
    |t₁-t| ≤ r/16 →
    -- the sizes of the smaller radius
    300*r' ≤ r → 12*r' ≤ δ*r → S.W r' ≤ S.W r → C*S.W (6*r') ≤ S.W r →
    2*(h + C*S.B (6*r')) + 5*(C*S.B (6*r')) ≤ ξ*S.B r →
    Long S v K₀ Λ δ η M r t x X → FiniteSearch Y →
    let u := gridCutTime S r t x
    let y := gridCutSite S r t x
    let u' := gridCutTime S r' t x
    let y' := gridCutSite S r' t x
    Replaced v N (6*r') (S.W (6*r')) K C' C D (h + C*S.B (6*r')) (S.B (6*r'))
      (u'-3*r') (u'-6*r') (u'+6*r') y' (siteWindow y' (D*S.W r')) X Y (rewards l) L R i k s s' →
    (∀ j, StaysIn (u-6*r) (12*r) y ((D-1)*S.W r) (L j) ∧
      StaysIn (u-6*r) (12*r) y ((D-1)*S.W r) (R j)) →
    ∀ (j : Bool) (p q : History) (e : ℝ), e ≤ ξ*S.B r →
      Contender (whole N X) (price (rewards l) j) e p →
      Contender (whole N X) (price (rewards l) j) e q →
      StaysIn (t₁-8*r) (16*r) x (D₀*S.W r) p → StaysIn (t₁-8*r) (16*r) x (D₀*S.W r) q →
      ((∃ z : ℝ, t₁-4*r ≤ z ∧ z+r/16 ≤ t₁+4*r ∧
          ∀ c, time c ∈ Ioo z (z+r/16) → ¬ p.MeetsAt q none c) ∨
        (ω + 2*η ≤ w/10 ∧ ∃ c, p.On none c ∧ q.On none c ∧ time c = t₁ ∧
          w*S.W r/10 < |(p.site c:ℝ) - q.site c|)) →
      ∀ g : ℤ → ℤ → WithBot ℝ, PricesAt N (u-6*r) (12*r) Y (rewards l) j g →
        PriceFail (u-6*r) (12*r) y (D*S.W r) ((D-1)*S.W r) (2*ξ*S.B r) (ω*S.W r) (r/100)
          (pairPrice g) Y

end TetrominoDeposition.Exchange
