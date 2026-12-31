/-
Le Chen. The test after a successful change. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

def Visit (r W : ℝ) (z : Centre) (p : History) :=
  ∃ c, p.On none c ∧ InBox r W z (time c) (p.site c)

def DisjointAt (N h t : ℝ) (X : AxisZ) (b : Rewards) : Prop :=
  ∃ p : Bool → History, Early t (p false) (p true) ∧
    ∀ j, Contender (whole N X) (price b j) h (p j)

def AfterTest (N r B W C : ℝ) (z : Centre) (X : AxisZ) (b : Rewards) : Prop :=
  (∃ p : Bool → History,
    Early (z.1-2*r) (p false) (p true) ∧
    ∀ j, Contender (whole N X) (price b j) (8*(C*B)) (p j) ∧ Narrow r W C z (p j)) ∧
  ¬ DisjointAt N (8*(C*B)) (z.1+r) X b ∧
  ∀ j p, Contender (whole N X) (price b j) (8*(C*B)) p → Visit r W z p

end TetrominoDeposition.Shells.Count
