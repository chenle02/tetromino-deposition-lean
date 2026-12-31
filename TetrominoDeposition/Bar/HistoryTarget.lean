/-
Le Chen. Histories of the upright bar and their reward. Statements only. EDGE-FIRST ONLY: from
here on the port is for a jar with edge-first contact at every ring, as in T:sh-order. Book,
Chapter 20 ("the upright bar with edge-first contact alone", E:sh-bar-I). The three facts on
the reward alone hold for both contacts; `EdgeTags` is where the restriction enters. One-cell
versions: `Decision.reward`, `History.reward` (Shells/History.lean), `read_reward`
(Shells/Diameter/ReadSite.lean), the last clause of `Cutting` (Shells/Ordinary.lean).

What is used unchanged. The bar and the cell read the same sites, so `Decision.Allowed`,
`History.Valid`, `History.Across`, `cutting`, `probe_pair`, `readSet`, `readSet_meas`,
`readHistory_valid` and `readHistory_iff` hold for the bar as they stand. In `Cutting` only the
clause on `History.reward` is about the cell; `BarRewardJoin` is its form for the bar.
-/
module

public import TetrominoDeposition.Bar.PriceDefs
public import TetrominoDeposition.Shells.Diameter.ReadSite

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Bar

open Graphical Cell Shells

/-- The marks of T:sh-order: edge-first at every ring. -/
def edgeMarks : Marks := barMarks fun _ => true

/-- The clocks `n` as an axis with edge-first records only, as `countedAt` reads them. -/
def edgeAxis (n : Counts) : AxisZ := (0, storeField (fieldOf n fun _ => true))

/-- What one recorded action earns: 4 for a stay, 3 for a move, 0 without a launch. -/
def actionReward (d : Decision) : ℤ :=
  match d.tag with
  | some z => weight ((1, z.2) : Mark) 0 d.move
  | none => 0

/-- What a history earns. -/
def historyReward (p : History) : ℤ := (p.steps.map actionReward).sum

/-- The reward is 3 for each launch above the reward of the cell, which counts the stays. -/
def BarRewardSplit : Prop :=
  ∀ p : History, (∀ d ∈ p.steps, d.Allowed) →
    historyReward p = 3 * (p.steps.countP (fun d => d.tag.isSome) : ℤ) + p.reward

/-- The reward adds up over a join. -/
def BarRewardJoin : Prop :=
  ∀ p q : History, historyReward (p.join q) = historyReward p + historyReward q

/-- The reward of a history read from a script is measurable. -/
def BarRewardMeas : Prop :=
  ∀ (a b : Layer) (i : Diameter.Script),
    Measurable fun X => historyReward (Diameter.readHistory a b i X)

/-- With edge-first rings only, every recorded action has an edge-first tag. -/
def EdgeTags : Prop :=
  ∀ n : Counts, regular n → ∀ p : History, p.Valid (edgeAxis n) none →
    ∀ d ∈ p.steps, ∃ x : ℤ, d.tag = some (x, true)

end TetrominoDeposition.Bar
