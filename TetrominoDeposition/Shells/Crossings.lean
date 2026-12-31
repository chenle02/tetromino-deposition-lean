/-
Le Chen. S4 obligations for crossings and joint spacing. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Events

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ)

def BoxCrossing (v a b d : ℝ) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  Crossing v a b d X p ∧ p.Confined none J

/-- Faces and both layers of all launches count for disjointness. -/
def ManyCrossings (v a b d : ℝ) (J : Set ℤ) (k : ℕ) (X : AxisZ) : Prop :=
  ∃ p : Fin k → History, (∀ i, BoxCrossing v a b d J X (p i)) ∧
    Pairwise (fun i j => (p i).Apart (p j) none)

/-- S4 intermediate obligation, with k the number of cheap paths
retained after the flow argument. -/
def CrossingTransfer (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ (J : Set ℤ), J.Finite → ∀ (d : ℝ) (k : ℕ), 0 < k →
    ∃ A B, Reads (ManyCrossings v a b d J k) A ∧
      Reads (fun X => ∃ p, BoxCrossing v a b d J X p) B ∧ μ A ≤ (μ B) ^ k

/-- No spatial box on intermediate positions or endpoints. -/
def Spaced (v a b r d w : ℝ) (X Y : AxisZ) (p q : History) : Prop :=
  Crossing v a b d X p ∧ p.start ∈ siteWindow 0 r ∧
  Crossing v a b d Y q ∧ q.start ∈ siteWindow 0 r ∧ p.Close q none w

/-- S4 intermediate obligation. The two-copy comparison retains the
joint distance restriction at every layer in either record. -/
def SpacingTransfer (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ r d w : ℝ, 0 ≤ r → 0 ≤ w →
    ∃ A B, Reads (fun X => ∃ p q, Spaced v a b r d w X X p q ∧ p.Apart q none) A ∧
      ReadsPair (fun X => ∃ p q, Spaced v a b r d w X.1 X.2 p q) B ∧
      μ A ≤ (μ.prod μ) B

end TetrominoDeposition.Shells
