/-
Le Chen. Priced competitors, finite attainment, and simultaneous extreme winners. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Offers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical

variable (P : History → Prop) (f : Price)

/-- P specifies the entire comparison class, including the time faces,
the clocks and any spatial restriction on the maximization. -/
def Scores (p : History) (s : ℝ) : Prop :=
  P p ∧ ∃ r, f p.start p.finish r ∧ s = r + p.reward

def Maximum (m : WithBot ℝ) : Prop :=
  Best {s | ∃ p, Scores P f p s} m

def Attained : Prop := ∃ m : ℝ, Maximum P f ↑m

/-- An offer, the path and the maximum must all have finite values. -/
def Slack (p : History) (a : ℝ) : Prop :=
  ∃ m s : ℝ, Maximum P f ↑m ∧ Scores P f p s ∧ a = m - s

def Contender (a : ℝ) (p : History) : Prop :=
  ∃ d, Slack P f p d ∧ d ≤ a

def Winner (p : History) : Prop := Slack P f p 0

/-- The sign applies on every layer at once. Only split prices enter.
For a free end the common terminal reward is zero everywhere. -/
def Extreme (right : Bool) (initial : ℤ → ℝ → Prop)
    (terminal : ℤ → WithBot ℝ) (p : History) : Prop :=
  let w := Winner P (SplitPrice initial terminal)
  w p ∧ ∀ q, w q → ∀ c, p.On none c →
    if right then q.site c ≤ p.site c else p.site c ≤ q.site c

end TetrominoDeposition.Shells
