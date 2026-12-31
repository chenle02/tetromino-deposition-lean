/-
Le Chen. The path conditions at one centre. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Problems

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

def Early (t : ℝ) (p q : History) :=
  ∀ c, time c ≤ t → ¬ p.MeetsAt q none c

def Narrow (r W C : ℝ) (z : Centre) (p : History) : Prop :=
  ∀ c, p.On none c → time c ∈ Icc (z.1-8*r) (z.1+8*r) →
    p.site c ∈ siteWindow z.2 (C*W)

def Link (v B W C y : ℝ) (X : AxisZ) (a b : Layer) (i j : ℤ) : Prop :=
  ∃ p, Endpoints X none a b i j p ∧ p.Confined none (siteWindow y (C*W)) ∧
    p.cost v ≤ C*B

/-- At the two fixed cuts take the layers enclosing the entire middle.
The universal test in the rectangle includes both sides of every launch. -/
def Middle (v r B W C : ℝ) (z : Centre) (X : AxisZ) (p : History) : Prop :=
  let a := before (z.1-2*r)
  let b := after (z.1+2*r)
  (p.restrict a b).centered v ≤ C*B ∧
    ∀ c, IsLayer none c → ∀ i, InBox r W z (time c) i →
      Link v B W C z.2 X a c (p.site a) i ∧ Link v B W C z.2 X c b i (p.site b)

def Evidence (v N r B W C : ℝ) (z : Centre) (X : AxisZ) (b : Rewards) : Prop :=
  ∃ p : Bool → History,
    Early (z.1-2*r) (p false) (p true) ∧
    ∀ j, Contender (whole N X) (price b j) (C*B) (p j) ∧
      Narrow r W C z (p j) ∧ Middle v r B W C z X (p j)

end TetrominoDeposition.Shells.Count
