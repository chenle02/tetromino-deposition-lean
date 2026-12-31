/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchExteriorTarget.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Sh.UprightMatch.Ends
public import TetrominoDeposition.Sh.UprightMatch.Range

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

/-- The witnesses q J of the two classes, with the offers c J: of slack at most τ B, at the
sites 0 and 1 of the cut, disjoint before it, and within K W up to the time distance 8r. -/
structure Witnesses (s : System) (r W B K τ : ℝ) (q : Bool → History) (c : Bool → ℝ) :
    Prop where
  runs : ∀ J, s.Runs none J (q J) (c J)
  slack : ∀ J, (Windows.best s J) - τ*B ≤ c J + (pay (q J))
  cut : ∀ J, |((q J).site (before 0) : ℝ)| ≤ 1
  apart : ∀ i J, i ≠ J → ∀ d, time d < 0 → ¬ (q J).MeetsAt (q i) none d
  range : ∀ J d, (q J).On none d → |time d| ≤ 8*r → |((q J).site d : ℝ)| ≤ K*W
  left : (q true).site (before 0) = 0 ∧ (q false).site (before 0) = 1

/-- What parts (b) and (c) use of the original system: tests 1 to 3 and the witnesses. The
site radius is K, and L the bound of test 1 at K. -/
structure Outside (S : Scales) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System)
    (q : Bool → History) (c : Bool → ℝ) : Prop where
  orig : Original S r D₀ ξ ξ' w τ R s
  wit : Witnesses s r (S.W r) (S.B r) K τ q c
  conn : Swaps.Connections s.axis none v r (S.W r) (S.B r) 8 K (1/16) L δ η
  long : Swaps.LongPaths s.axis none v r (S.W r) (S.B r) 8 K L δ η R
  pos : 0 < r ∧ 0 ≤ S.W r ∧ 0 ≤ S.B r ∧ 0 ≤ δ ∧ δ ≤ 1/4
  small : τ ≤ ξ ∧ ξ ≤ 1
  radii : K ≤ D₀ ∧ L ≤ D₀

/-- Part (b), E:tt-wrong. A changed path p with an offer of the class J that sees the original
clocks up to the time t, near -2r, and is there near the witness i. Its prefix costs at
least the least cost of J less the suffix of the witness i, and ξ more if i is not J. -/
def FirstExterior : Prop :=
  ∀ (S : Scales) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System) (q : Bool → History)
    (c : Bool → ℝ), Outside S v r D₀ ξ ξ' w τ R K L δ η s q c →
  ∀ (Y : AxisZ) (o : ZeroOption) (p : History) (g t : ℝ) (i J : Bool), Cutting Y →
    p.Across Y o (before (-s.cut.1)) (before s.rest) → Offered s J p.start g →
    p.On o (before t) → SeesSame Y s.axis p p.first (before t) → |-(2*r) - t| ≤ δ*r →
    |(p.site (before t) : ℝ)| ≤ K * S.W r →
    |((q i).site (before (-(2*r))) : ℝ) - p.site (before t)| ≤ δ * S.W r →
    classCost s v J - (cost v ((q i).restrict (before (-(2*r))) (q i).last)) +
        ((if i = J then 0 else ξ) - η) * S.B r ≤
      (cost v (p.restrict p.first (before t))) - g

/-- Part (c). After the last strip the changed path costs at least the suffix of the
witness i from 2r on, up to the tolerance of test 1 and the slack τ. -/
def LastExterior : Prop :=
  ∀ (S : Scales) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System) (q : Bool → History)
    (c : Bool → ℝ), Outside S v r D₀ ξ ξ' w τ R K L δ η s q c →
  ∀ (Y : AxisZ) (o : ZeroOption) (p : History) (t : ℝ) (i : Bool), Cutting Y →
    p.Across Y o (before (-s.cut.1)) (before s.rest) →
    p.On o (after t) → SeesSame Y s.axis p (after t) p.last → |2*r - t| ≤ δ*r →
    |(p.site (after t) : ℝ)| ≤ K * S.W r →
    |((q i).site (before (2*r)) : ℝ) - p.site (after t)| ≤ δ * S.W r →
    (cost v ((q i).restrict (before (2*r)) (q i).last)) - (η+τ) * S.B r ≤
      (cost v (p.restrict (after t) p.last))

end TetrominoDeposition.Sh.Upright.MatchPort
