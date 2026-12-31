/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Payments and
quantile rounding on every regular record, including either mark. Adapted from
Shells.Interior, Flow, PackJoin and Shells.Crossings.
-/
module

public import TetrominoDeposition.Sh.UprightBandsTarget
public import TetrominoDeposition.Shells.Interior.FlowProof
public import TetrominoDeposition.Shells.Variables.Extrema

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ)

/-- Pay the actual tagged action in quarter units. -/
abbrev History.bandCost (p : History) (v : ℝ) := Sh.Upright.cost v p

namespace Interior.BarBand

variable {X : AxisZ} {p q : History} {a b c : Layer}

lemma join_cost (he : p.last = q.first) (v : ℝ) :
    (p.join q).bandCost v = p.bandCost v + q.bandCost v := by
  simp only [History.bandCost, Sh.Upright.cost, Sh.Upright.pay, Bar.historyReward,
    History.join, History.duration, List.map_append, List.sum_append, Int.cast_add, he]
  ring

lemma splice_cost_split (hc : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc' : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    (p.restrict a c).bandCost v =
      (p.restrict a b).bandCost v + (p.restrict b c).bandCost v := by
  have ha' : p.On none a := ⟨ha, hw.1, hw.2.1.trans hw.2.2⟩
  have hc'' : p.On none c := ⟨hc', hw.1.trans hw.2.1, hw.2.2⟩
  have hv := (hc.1 p none hp a c ha hc' hw).1.1
  have h := hc.2.1 _ none hv b ⟨hb,hab,hbc⟩
  change ((p.restrict a c).restrict a b).join ((p.restrict a c).restrict b c) = _ at h
  rw [Variables.cut_cut hc hp ha' hc'' le_rfl hab hbc,
    Variables.cut_cut hc hp ha' hc'' hab hbc le_rfl] at h
  exact (congrArg (fun q : History => q.bandCost v) h).symm.trans (join_cost rfl v)

/-- In the crossing reader the budget is attached to the two fixed faces. -/
def Crossing (v a b d : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (after b) ∧ p.bandCost v ≤ d

def BoxCrossing (v a b d : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  Crossing v a b d X p ∧ p.Confined none J

def ManyCrossings (v a b d : ℝ) (J : Set ℤ) (k : ℕ) (X : AxisZ) : Prop :=
  ∃ p : Fin k → History, (∀ i, BoxCrossing v a b d J X (p i)) ∧
    Pairwise (fun i j => (p i).Apart (p j) none)

def CrossingTransfer (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ (J : Set ℤ), J.Finite → ∀ (d : ℝ) (k : ℕ), 0 < k →
    ∃ A B, Reads (ManyCrossings v a b d J k) A ∧
      Reads (fun X => ∃ p, BoxCrossing v a b d J X p) B ∧ μ A ≤ (μ B) ^ k

/-- Use finite types for the internal list. The public reader encodes it by a length. -/
def Light (a b v d : ℝ) (J : Set ℤ) (X : AxisZ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Layer) (i : Fin n → ℤ) (w : Fin n → ℝ),
    (∀ j, Vertex a b J X (c j) (i j) ∧ 0 ≤ w j) ∧
    (∑ j, w j) < k ∧
    ∀ p, BoxCrossing v a b d J X p →
      1 ≤ ∑ j, if p.site (c j) = i j then w j else 0

abbrev Packed := Sh.Upright.Bands.Packed

end Interior.BarBand

end TetrominoDeposition.Shells
