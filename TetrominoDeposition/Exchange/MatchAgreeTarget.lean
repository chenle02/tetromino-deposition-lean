/-
Le Chen. A part of the proof: how the paths of a changed system t and of the original
system s, whose clocks t has near the cut, give the agreement of the arrays. `Compared` is the
comparison path through a specified site, `Rebuilt` the path put together from a path of large
saving, and `ArraysAgree` the conclusion from both. Book, Chapter 16, "A comparison through a
specified site" and "The windows and the arrays".
-/
module

public import TetrominoDeposition.Exchange.MatchMeet
public import TetrominoDeposition.Exchange.MatchCatch
public import TetrominoDeposition.Exchange.MatchThrough
public import TetrominoDeposition.Exchange.MatchExteriorTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables

/-- Every site b of the window, at the times -hr and hr, lies on an ordinary path of t of the
class J whose cost is at most m J + ζ B. -/
def Compared (t : System) (v r W B h w ζ : ℝ) (m : Bool → ℝ) : Prop :=
  ∀ J, ∀ b ∈ siteWindow 0 (w*W), ∃ g,
    Through t v J (-(h*r)) b g (m J + ζ*B) ∧ Through t v J (h*r) b g (m J + ζ*B)

/-- A path p of t, ordinary or with an option, of cost at most m J + B gives an ordinary path
u of s, of slack y B, which pays for the slack, agrees with p on both sides of the filled
region, and passes close to p there. In between p stays in |x| ≤ Λ W. -/
def Rebuilt (s t : System) (v r W B ξ h ζ f Λ : ℝ) (m : Bool → ℝ) : Prop :=
  ∀ o, o = none ∨ o ∈ sixOptions → ∀ (J : Bool) (p : History) (g : ℝ), t.Runs o J p g →
    p.cost v - g ≤ m J + B →
    ∃ (i : Bool) (c y : ℝ) (u : History), 0 ≤ y ∧ s.Runs none i u c ∧
      s.best i - (c + u.reward) = y*B ∧
      (y + (if i = J then 0 else ξ) - ζ)*B ≤ p.cost v - g - m J ∧
      (∀ a ∈ Icc (before (-(7/16*r))) (before (-(h*r))), u.site a = p.site a) ∧
      (∀ a ∈ Icc (before (r/8)) (before (7/16*r)), u.site a = p.site a) ∧
      |(p.site (before (-(h*r))):ℝ) - u.site (before 0)| ≤ f*W ∧
      |(p.site (before (h*r)):ℝ) - u.site (before 0)| ≤ f*W ∧
      ∀ a, IsLayer o a → before (-(7/16*r)) ≤ a → a ≤ before (7/16*r) →
        |(p.site a:ℝ)| ≤ Λ*W

/-- The arrays of t agree with those of s in the windows, and the best values of t are
-m J + v * duration up to one unit B. s is the original of the clocks near the cut; the values m
belong to the original of the exterior, so they do not mention s.
There are two tolerances, as in the book. The comparison through a general site of the window
costs ω, the change of the least cost when the end moves by w W. It is small against ξ only, as w
comes before ξ'. The comparison through the site 0 (window radius 0) costs ζ, small against ξ'. -/
def ArraysAgree : Prop :=
  ∀ (S : Scales) (v r D D₀ ξ ξ' w τ R K h ω ζ f Λ R' L : ℝ) (s t : System)
    (q : Bool → History) (c : Bool → ℝ) (m : Bool → ℝ),
  0 < r → 0 < S.W r → 0 < S.B r → 0 < h → h ≤ 1/16 → 0 < ξ' → ξ' ≤ ξ → ξ ≤ 1 →
  0 ≤ τ → 0 ≤ ω → 0 ≤ ζ → 8*(ω+ζ+τ) < ξ → 8*(ζ+τ) < ξ' →
  0 ≤ f → 1 ≤ w/10*S.W r → f + w/5 ≤ w → w < 1/4 →
  0 ≤ Λ → 1 ≤ D₀ → D₀ < R' → Λ < R' → 2*Λ < D → 0 < L → 5*L ≤ τ*S.B r →
  Original S r D₀ ξ ξ' w τ R s → Witnesses s r (S.W r) (S.B r) K τ q c →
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

end TetrominoDeposition.Exchange.Match
