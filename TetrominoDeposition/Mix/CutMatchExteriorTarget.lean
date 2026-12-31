/-
Le Chen. A part of the proof: `Exchange/MatchExteriorTarget` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchExteriorTarget
public import TetrominoDeposition.Mix.CutMatchRange
public import TetrominoDeposition.Mix.CutMatchBase
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Exchange.MatchEnds
public import TetrominoDeposition.Exchange.MatchRange

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

/-- Part (a). The original system has witnesses. Test 1 at the site radius 1 gives their
range, as they pass the cut at 0 and 1. -/
def HasWitnesses : Prop :=
  ∀ (S : Spans) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System), 0 < r → 1 ≤ S.W r →
    0 ≤ S.B r → τ ≤ 1 → L ≤ K → Original S r D₀ ξ ξ' w τ R s →
    OfferedPaths s.axis none v r (S.W r) (S.B r) 8 1 L δ η S.last R →
    ∃ q c, Match.Witnesses s r (S.W r) (S.B r) K τ q c

/-- What parts (b) and (c) use of the original system: tests 1 to 3 and the witnesses. The
site radius is K, and L the bound of test 1 at K. -/
structure Outside (S : Spans) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System)
    (q : Bool → History) (c : Bool → ℝ) : Prop where
  orig : Original S r D₀ ξ ξ' w τ R s
  wit : Match.Witnesses s r (S.W r) (S.B r) K τ q c
  conn : Connections s.axis none v r (S.W r) (S.B r) 8 K (1/16) L δ η
  long : OfferedPaths s.axis none v r (S.W r) (S.B r) 8 K L δ η S.last R
  pos : 0 < r ∧ 0 ≤ S.W r ∧ 0 ≤ S.B r ∧ 0 ≤ δ ∧ δ ≤ 1/4
  small : τ ≤ ξ ∧ ξ ≤ 1
  radii : K ≤ D₀ ∧ L ≤ D₀

/-- Part (b), E:tt-wrong. A changed path p with an offer of the class J that sees the original
clocks up to the time t, near -2r, and is there near the witness i. Its prefix costs at
least the least cost of J less the suffix of the witness i, and ξ more if i is not J. -/
def FirstExterior : Prop :=
  ∀ (S : Spans) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System) (q : Bool → History)
    (c : Bool → ℝ), Outside S v r D₀ ξ ξ' w τ R K L δ η s q c →
  ∀ (Y : AxisZ) (o : ZeroOption) (p : History) (g t : ℝ) (i J : Bool), Cutting Y →
    p.Across Y o (before (-s.cut.1)) (before s.rest) → Offered s J p.start g →
    p.On o (before t) → SeesSame Y s.axis p p.first (before t) → |-(2*r) - t| ≤ δ*r →
    |(p.site (before t) : ℝ)| ≤ K * S.W r →
    |((q i).site (before (-(2*r))) : ℝ) - p.site (before t)| ≤ δ * S.W r →
    classCost s v J - ((q i).restrict (before (-(2*r))) (q i).last).cost v +
        ((if i = J then 0 else ξ) - η) * S.B r ≤
      (p.restrict p.first (before t)).cost v - g

/-- Part (c). After the last strip the changed path costs at least the suffix of the
witness i from 2r on, up to the tolerance of test 1 and the slack τ. -/
def LastExterior : Prop :=
  ∀ (S : Spans) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : System) (q : Bool → History)
    (c : Bool → ℝ), Outside S v r D₀ ξ ξ' w τ R K L δ η s q c →
  ∀ (Y : AxisZ) (o : ZeroOption) (p : History) (t : ℝ) (i : Bool), Cutting Y →
    p.Across Y o (before (-s.cut.1)) (before s.rest) →
    p.On o (after t) → SeesSame Y s.axis p (after t) p.last → |2*r - t| ≤ δ*r →
    |(p.site (after t) : ℝ)| ≤ K * S.W r →
    |((q i).site (before (2*r)) : ℝ) - p.site (after t)| ≤ δ * S.W r →
    ((q i).restrict (before (2*r)) (q i).last).cost v - (η+τ) * S.B r ≤
      (p.restrict (after t) p.last).cost v

end TetrominoDeposition.Mix.CutMatching
