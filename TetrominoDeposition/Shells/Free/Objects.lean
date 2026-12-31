/-
Le Chen. Deterministic time cuts, exponential weights and the two extension problems.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

def anchor (S : Scales) (s : ℝ) (z i : ℤ) : ℤ := z + i * ⌈S.W s⌉

def cuts (a s : ℝ) : Set ℝ :=
  Icc a (a+s) ∩ insert a (insert (a+s) (Set.range fun q : ℚ => (q:ℝ)))

lemma cuts_countable (a s : ℝ) : (cuts a s).Countable :=
  (((Set.countable_range _).insert _).insert _).mono inter_subset_right

def Candidate (S : Scales) (a s : ℝ) (z i j : ℤ) (X : AxisZ) (p : History) : Prop :=
  Between S a s z i j X p ∧ ∃ l ∈ cuts a s, ∃ u ∈ cuts a s, l < u ∧
    p.first = before l ∧ p.last = after u

def weight (S : Scales) (v rate s : ℝ) (p : History) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rate * (p.centered v / S.B s)))

def value (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (X : AxisZ) : ℝ≥0∞ :=
  ⨆ p : History, ⨆ (_ : Between S a s z i j X p), weight S v rate s p

def Bridges (S : Scales) (v C a s : ℝ) (z i j : ℤ) (X : AxisZ) : Prop :=
  (∀ l ∈ cuts a s, ∀ x ∈ bin S s z i, ∃ p,
    Endpoints X none (before (a-s)) (before l) (anchor S s z i) x p ∧ p.cost v ≤ C*S.B s) ∧
  ∀ u ∈ cuts a s, ∀ y ∈ bin S s z j, ∃ p,
    Endpoints X none (after u) (before (a-s+3*s)) y (anchor S s z j) p ∧ p.cost v ≤ C*S.B s

def Connectors (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ a : ℝ, ∀ z i j : ℤ, ∃ F : Set AxisZ,
    Reads (Bridges S v C a s z i j) F ∧ (∀ D : Diameter.Region, D.Increasing F) ∧
      1/2 ≤ μ.real F

end TetrominoDeposition.Shells.Free
