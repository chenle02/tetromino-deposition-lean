/-
Le Chen. T:sh-order, I14b. W2 of L:sh-i14, reconstructing an ordinary path of the inner
original from a path of a changed assignment. Book, Chapter 20, with (L:sh-w2). Deterministic.
The lines and the additions are those of W1 (I14a). Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightChangesTarget
public import TetrominoDeposition.Exchange.MatchJoinTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical (Counts)
open Shells
open Cell (AxisZ Copies Tag fillAt)
open Exchange (Cut System sixOptions)
open Exchange.Match (Bounds stripStart stripSpan stripLines)
open Shells.Variables (Scales side)
open Shells.Lines (Datum Allowed)

/-! ### The common hypotheses of W2 and W3 -/

/-- The parameters at one radius. Dc bounds the lines and δ separates them.
D₀ is the range in R4, D the box, Hc and e the threshold and the accuracy
of D3. ε is the error of the witnesses and τ that of test 2. -/
structure Parameters where
  E : Bounds
  Φ : Finset (ℝ × ℝ × ℝ)
  Dc : ℝ
  D₀ : ℝ
  D : ℝ
  Hc : ℝ
  ξ : ℝ
  ξ' : ℝ
  w : ℝ
  δ : ℝ
  ε : ℝ
  h : ℝ
  e : ℝ
  τ : ℝ

/-- The conclusion of LineData for one original with its witnesses. -/
structure Drawn (S : Scales) (v r Dc δ ε : ℝ) (d : Cuts.Data) (m : Counts) (o : Cut)
    (p : Bool → History) (a : Bool → ℝ) : Prop where
  allowed : ∀ i, Allowed Dc δ (stripSpan i) (lines S v r d m o p a i)
  close : |tail S v r d o p false 0| ≤ ε
  bounds : ∀ J u, |u| ≤ 8 →
    |place S r d o p J u| ≤ Dc ∧ |head S v r d m o p a J u| ≤ Dc ∧
    |tail S v r d o p J u| ≤ Dc ∧
    head S v r d m o p a J u + tail S v r d o p J u ∈ Icc 0 ε

/-- Two originals at their cuts, each with its two ordinary witnesses. -/
structure Originals where
  d : Bool → Cuts.Data
  m : Bool → Counts
  o : Bool → Cut
  p : Bool → Bool → History
  a : Bool → Bool → ℝ

namespace Originals

variable (O : Originals)

def system (k : Bool) : System := Refill.system (O.d k) (O.m k) (O.o k)

/-- The lines of E:sh-match-2, for the strip and the copy. -/
def schedule (S : Scales) (v r : ℝ) (i : Fin 4) (k : Bool) : Fin (stripLines i) → Datum :=
  lines S v r (O.d k) (O.m k) (O.o k) (O.p k) (O.a k) i

/-- Tests 1–3 on the clocks Z, before any change, and the lines of W1. -/
structure Pass (q : Parameters) (S : Scales) (v r L R : ℝ) (Z : Copies) : Prop where
  admitted : Admitted q.E q.Φ S v r q.D q.h R Z
  sees : ∀ k, Sees (side k Z) (O.system k)
  ready : ∀ k, Ready S r L q.τ R (O.d k) (O.m k) (O.o k)
  meets : ∀ k, Refill.Tests S (O.d k) (O.m k) (O.o k) r q.D₀ q.ξ q.ξ' q.w
  witnesses : ∀ k, Witnesses (O.d k) (O.m k) (O.o k) L (O.p k) (O.a k)
  drawn : ∀ k, Drawn S v r q.Dc q.δ q.ε (O.d k) (O.m k) (O.o k) (O.p k) (O.a k)

/-- The success event of W1 for one filling f, admitted before the additions.
Y has the additions pts and no filling. -/
structure Changed (q : Parameters) (S : Scales) (v r R : ℝ) (σ : Fin 4 → ℝ)
    (pts : Bool → Set (ℝ × Tag)) (Z Y f : Copies) : Prop where
  added : Exchange.Match.Added S r q.D pts Z Y
  marks : ∀ k, ∀ u ∈ pts k, u.2.2 = true
  filled : Admitted q.E q.Φ S v r q.D q.h R (fillAt (Exchange.Match.hole S r q.D q.h) Z f)
  lined : Lined S v r q.Dc q.D q.e q.Hc σ pts (O.schedule S v r)
    (fillAt (Exchange.Match.hole S r q.D q.h) Y f)

/-- A system t of the assignment (k,l) of Y filled by f. The horizon, the
list and the cut are those of k. -/
def Assigned (q : Parameters) (S : Scales) (r : ℝ) (Y f : Copies) (k l : Bool)
    (t : System) : Prop :=
  Windows.Admissible t ∧ t.hor = (O.system k).hor ∧ t.list = (O.system k).list ∧
    t.cut = (O.system k).cut ∧
    Sees (Exchange.Match.assigned S r q.D
      (fillAt (Exchange.Match.hole S r q.D q.h) Y f) k l) t

end Originals

/-! ### W2 -/

/-- The path uses an addition of the strip i, at the time u. -/
def UsesAt (S : Scales) (r D : ℝ) (pts : Bool → Set (ℝ × Tag)) (k l : Bool) (i : Fin 4)
    (p : History) (u : ℝ) : Prop :=
  u ∈ Ioo (stripStart r i) (stripStart r i + stripSpan i*r) ∧
    ∃ z, (u,z) ∈ Exchange.Match.seen S r D pts k l ∧ p.Uses u z

/-- The path p of t and the ordinary path q of s. They coincide on
[-3/8,-1/4] and [1/4,3/8], q stays within D₀ on [-8,8], and at the cut it is
within θ of p at the two windows. -/
def Follows (S : Scales) (r D₀ h θ : ℝ) (p q : History) : Prop :=
  (∀ c, IsLayer none c → time c ∈ Icc (-(3/8*r)) (-(1/4*r)) ∪ Icc (1/4*r) (3/8*r) →
    q.site c = p.site c) ∧
  (∀ c, IsLayer none c → |time c| ≤ 8*r → |(q.site c : ℝ)| ≤ D₀ * S.W r) ∧
  ∀ c, IsLayer none c → time c = 0 →
    |(q.site c : ℝ) - p.site (before (-(h*r)))| ≤ θ * S.W r ∧
    |(q.site c : ℝ) - p.site (after (h*r))| ≤ θ * S.W r

/-- L:sh-w2 at one radius, with E:sh-match-3 multiplied by b(r). The score
c + pay p is v N - V b(r) and the saving is the sum of the four σ_i. The slack
of q is taken in its own class i, in the original l. -/
def Rebuilds (q : Parameters) (S : Scales) (v r θ : ℝ) (σ : Fin 4 → ℝ) : Prop :=
  ∀ (O : Originals) (L R : ℝ) (Z Y f : Copies) (pts : Bool → Set (ℝ × Tag)),
    O.Pass q S v r L R Z → O.Changed q S v r R σ pts Z Y f →
  ∀ (k l : Bool) (t : System), O.Assigned q S r Y f k l t →
  ∀ opt : ZeroOption, opt = none ∨ opt ∈ sixOptions →
  ∀ (J : Bool) (p : History) (c : ℝ), t.Runs opt J p c →
    let target := Windows.best (O.system k) J + (∑ i, σ i) * S.B r
    target - S.B r ≤ c + pay p →
    (∀ i, ∃ u, UsesAt S r q.D pts k l i p u) ∧
    (∀ b, IsLayer opt b → (∀ u, UsesAt S r q.D pts k l 1 p u → after u ≤ b) →
      (∀ u, UsesAt S r q.D pts k l 2 p u → b ≤ before u) →
      |(p.site b : ℝ)| < q.D/4 * S.W r) ∧
    ∃ (i : Bool) (p' : History) (c' : ℝ), (O.system l).Runs none i p' c' ∧
      Follows S r q.D₀ q.h θ p p' ∧
      Windows.best (O.system l) i - (c' + pay p') + (if i = J then 0 else q.ξ * S.B r) ≤
        target - (c + pay p) + θ * S.B r

/-- W2. The bounds D₀, D and Hc are taken in this order, from IV.2 and Dc.
Then come ξ and δ, and last the error θ. For given h and e the radius is
large, so θ is the error left after n tends to infinity. Only the first
meeting test of R4 is used, so ξ' and w are arbitrary. -/
def Reconstruction (S : Scales) (v : ℝ) : Prop :=
  ∀ (E : Bounds) (Dc : ℝ), 2 ≤ Dc →
  ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ D₀ : ℝ, A₀ ≤ D₀ →
  ∃ A₁ : ℝ, Dc+3 < A₁ ∧ D₀ ≤ A₁ ∧ ∀ D : ℝ, A₁ ≤ D →
  ∃ A₂ : ℝ, Dc+1 < A₂ ∧ ∀ Hc : ℝ, A₂ ≤ Hc →
  ∀ ξ : ℝ, ξ ∈ Ioc 0 1 → ∀ δ : ℝ, δ ∈ Ioo 0 1 → ∀ θ : ℝ, 0 < θ →
  ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (ε h₀ e₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧
    0 < ε ∧ h₀ ∈ Ioo 0 (1/16) ∧ e₀ ∈ Ioo 0 (δ/20) ∧
  ∀ h : ℝ, h ∈ Ioc 0 h₀ → ∀ e : ℝ, e ∈ Ioc 0 e₀ →
  ∃ τ r₀ : ℝ, 0 < τ ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ ξ' w : ℝ,
  ∀ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) →
    Rebuilds ⟨E,Φ,Dc,D₀,D,Hc,ξ,ξ',w,δ,ε,h,e,τ⟩ S v r θ σ

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

/-- I14b. W2 from the finite searches of the bar. -/
def UprightReconstruct.{u} : Prop :=
  UprightPaths.{u} → Upright.PriceUnits →
    ∀ (S : Shells.Variables.Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
      Upright.Matching.Reconstruction S (g 0)

end TetrominoDeposition.Sh
