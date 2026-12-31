/-
Le Chen. A failure around the cut is a failure beside the small box: the
separation at the cut is still seen at the lower face of the box, since the paths move little
in a short time. Book, Chapter 16. Lemmas of the proof of P:tt-many, not statements.
-/
module

public import TetrominoDeposition.Exchange.OptionsChildTarget
public import TetrominoDeposition.Exchange.OptionsWindowTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables (LongPaths)

/-- Between layers of [a,a+t] at most δ apart in time the path moves by at most κ. -/
def Moves (a t δ κ : ℝ) (p : History) : Prop :=
  ∀ c d, p.On none c → p.On none d → c ≤ d → time c ∈ Icc a (a+t) → time d ∈ Icc a (a+t) →
    time d - time c ≤ δ → |(p.site d:ℝ) - p.site c| ≤ κ

/-- The hypothesis in brackets is the conclusion of `FailureSupply`: no meeting in an interval
of length m, or a distance above H at one layer. The box [lo,hi] may contain that layer. -/
def BesideSupply : Prop :=
  ∀ (X : AxisZ) (N a t lo hi m H h l κ : ℝ) (p q : History),
    whole N X p → whole N X q → 0 ≤ a → a+t ≤ N → a ≤ lo → lo ≤ hi → hi ≤ a+t →
    Moves a t (hi-lo) κ p → Moves a t (hi-lo) κ q → 0 ≤ κ →
    2*l + (hi-lo) ≤ m → h + 2*κ ≤ H →
    ((∃ x : ℝ, a ≤ x ∧ x+m ≤ a+t ∧ ∀ c, time c ∈ Ioo x (x+m) → ¬ p.MeetsAt q none c) ∨
      ∃ c, p.On none c ∧ q.On none c ∧ time c ∈ Icc a (a+t) ∧
        H < |(p.site c:ℝ) - q.site c|) →
    FailsBeside a t lo hi h l p q

/-- The modulus of near-maximal paths, by the second clause of `Controlled` in the estimate
of S1 for long paths. The hypotheses are those of `WideWindowSupply`. -/
def WideMotionSupply : Prop :=
  ∀ (X X₀ : AxisZ) (v N r W B T K Λ δ η M u h : ℝ) (y : ℤ) (l : Ordered.Offers),
    SeenFrom u y X₀ X → 0 < r → 0 ≤ T → 0 ≤ u → u ≤ N → r ≤ N → h ≤ B → N ≤ M →
    (∀ k, |(l.site k:ℝ)-y| ≤ M) → |(l.j:ℝ)-y| ≤ M →
    LongPaths X₀ none v r W B T K Λ δ η M →
    ∀ (j : Bool) (p : History), Contender (whole N X) (price (rewards l) j) h p →
      (∃ d, p.On none d ∧ |time d - u| ≤ T*r ∧ |(p.site d:ℝ)-y| ≤ K*W) →
      Moves (u-T*r) (2*(T*r)) (δ*r) (η*W) p

end TetrominoDeposition.Exchange
