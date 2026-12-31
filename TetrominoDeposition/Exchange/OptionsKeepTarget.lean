/-
Le Chen. One side of any old near-maximal path is kept when the clocks in the
box change, with a bounded increase of the slack. Book, Chapter 16. A lemma of the proof of
P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsFilled

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

/-- The setting of `OldWitness.evidence`: the old system X has the two witnesses, the new
system Y agrees with it off [lo,hi] × F, and both have the path estimates. At r = 6r'
and u = u'-3r' the time range is the cylinder [u'-6r',u'+6r'] of the failure test. -/
structure Replaced (v N r W K C C₀ A D b u lo hi : ℝ) (y : ℤ) (F : Set ℤ) (X Y : AxisZ)
    (f : Rewards) (L R : Bool → History) (i k : Bool → ℤ) (s t : Bool → ℝ) : Prop where
  old : OldWitness v N r W K C D u y X f L R i k s t
  cutX : Cutting X
  cutY : Cutting Y
  agree : AgreeOff lo hi F X Y
  scaleX : ∃ X₀, Scale v r W b K C₀ X₀ ∧ SeenFrom u y X₀ X
  scaleY : ∃ Y₀, Scale v r W b K C₀ Y₀ ∧ SeenFrom u y Y₀ Y
  const : 0 ≤ C₀
  room : Room N r (u,(y:ℝ))
  start : u-r/2 ≤ lo
  order : lo ≤ hi
  stop : hi ≤ u+3*r/2
  box : ∀ x ∈ F, |(x:ℝ)-y| ≤ A*W
  width : A*W+1 ≤ K*W
  loss : 0 ≤ D
  reached : Reached N Y f

/-- For an old path p of slack e there are two new paths of slack e + 2D + 5 C₀ b. The
first has the sites of p up to the box, the second from the box on. Elsewhere each has
the sites of p, of the old outer witness piece, or sites within C₀ W of the centre. -/
def KeepSupply : Prop :=
  ∀ (v N r W K C C₀ A D b u lo hi : ℝ) (y : ℤ) (F : Set ℤ) (X Y : AxisZ) (f : Rewards)
    (L R : Bool → History) (i k : Bool → ℤ) (s t : Bool → ℝ),
    Replaced v N r W K C C₀ A D b u lo hi y F X Y f L R i k s t →
    ∀ (j : Bool) (e : ℝ) (p : History), Contender (whole N X) (price f j) e p →
      (∃ q, Contender (whole N Y) (price f j) (e + (2*D + 5*(C₀*b))) q ∧
        (∀ c ∈ Icc (before 0) (before lo), q.site c = p.site c) ∧
        ∀ c, q.On none c → q.site c = p.site c ∨
          ((R j).On none c ∧ q.site c = (R j).site c) ∨ q.site c ∈ siteWindow y (C₀*W)) ∧
      ∃ q, Contender (whole N Y) (price f j) (e + (2*D + 5*(C₀*b))) q ∧
        (∀ c ∈ Icc (after hi) (after N), q.site c = p.site c) ∧
        ∀ c, q.On none c → q.site c = p.site c ∨
          ((L j).On none c ∧ q.site c = (L j).site c) ∨ q.site c ∈ siteWindow y (C₀*W)

end TetrominoDeposition.Exchange
