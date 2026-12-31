/-
Le Chen. A part of the proof: `Exchange/MatchAgreeTarget` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchMeet
public import TetrominoDeposition.Exchange.MatchCatch
public import TetrominoDeposition.Exchange.MatchThrough
public import TetrominoDeposition.Exchange.MatchAgreeTarget
public import TetrominoDeposition.Mix.CutMatchExteriorTarget
public import TetrominoDeposition.Exchange.MatchExteriorTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Shells Shells.Variables

/-- The arrays of t agree with those of s in the windows, and the best values of t are
-m J + v * duration up to one unit B. s is the original of the clocks near the cut; the values m
belong to the original of the exterior, so they do not mention s.
There are two tolerances, as in the book. The comparison through a general site of the window
costs ω, the change of the least cost when the end moves by w W. It is small against ξ only, as w
comes before ξ'. The comparison through the site 0 (window radius 0) costs ζ, small against ξ'. -/
def ArraysAgree : Prop :=
  ∀ (S : Spans) (v r D D₀ ξ ξ' w τ R K h ω ζ f Λ R' L : ℝ) (s t : System)
    (q : Bool → History) (c : Bool → ℝ) (m : Bool → ℝ),
  0 < r → 0 < S.W r → 0 < S.B r → 0 < h → h ≤ 1/16 → 0 < ξ' → ξ' ≤ ξ → ξ ≤ 1 →
  0 ≤ τ → 0 ≤ ω → 0 ≤ ζ → 8*(ω+ζ+τ) < ξ → 8*(ζ+τ) < ξ' →
  0 ≤ f → 1 ≤ w/10*S.W r → f + w/5 ≤ w → w < 1/4 →
  0 ≤ Λ → 1 ≤ D₀ → D₀ < R' → Λ < R' → 2*Λ < D → 0 < L → 5*L ≤ τ*S.B r →
  Original S r D₀ ξ ξ' w τ R s → Match.Witnesses s r (S.W r) (S.B r) K τ q c →
  -- a path of s of slack at most B near the cut is in the range of the tame paths
  (∀ J u g a, s.Runs none J u g → s.best J - S.B r ≤ g + u.reward → u.On none a →
    |time a| ≤ r → |(u.site a:ℝ)| ≤ (Λ+f+1)*S.W r →
    ∀ d, u.On none d → |time d| ≤ 8*r → |(u.site d:ℝ)| ≤ D₀*S.W r) →
  t.Admissible → 8*r ≤ t.cut.1 → 8*r ≤ t.rest →
  SameRegion s t (-(7/16*r)) (-(h*r)) (R'*S.W r) → SameRegion s t (h*r) (7/16*r) (R'*S.W r) →
  Compared s v r (S.W r) (S.B r) h w ω (classCost s v) →
  Compared t v r (S.W r) (S.B r) h w ω m →
  Compared t v r (S.W r) (S.B r) h 0 ζ m →
  Rebuilt s t v r (S.W r) (S.B r) ξ h ζ f Λ m →
  Agrees (windows S r D h w) L s t ∧ ∀ J, |classCost t v J - m J| ≤ ζ*S.B r

end TetrominoDeposition.Mix.CutMatching
