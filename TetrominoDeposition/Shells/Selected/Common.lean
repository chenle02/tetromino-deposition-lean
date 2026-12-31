/-
Le Chen. One site for all the priced lists with a common free end. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Heights
public import TetrominoDeposition.Shells.Selected.Observation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {Ω : Type*} [MeasurableSpace Ω]

def centre (T : ℝ) := before (0.45*T)

/-- The full marked histories agree on both exterior restrictions.
Keeping the starting site also keeps the chosen offer. -/
def Reroute (T : ℝ) (X : AxisZ) (p : History) (y : ℤ) : Prop :=
  ∃ q : History, slab 0 T X q ∧ p.start = q.start ∧ p.finish = q.finish ∧
    p.reward ≤ q.reward ∧ q.site (centre T) = y ∧
    q.restrict (before 0) (before (0.40*T)) = p.restrict (before 0) (before (0.40*T)) ∧
    q.restrict (after (0.49*T)) (after T) = p.restrict (after (0.49*T)) (after T)

/-- S_T(x) = L_a(x,y) + H(y), with all three rewards attained. -/
def ScoreIdentity (T : ℝ) (X : AxisZ) (x y : ℤ) : Prop :=
  ∃ s h : ℝ, IsGreatest {z : ℝ | ∃ p : History,
    Endpoints X none (before 0) (centre T) x y p ∧ z = p.reward} s ∧
    Greatest (fun p => p.Across X none (centre T) (after T)) y h ∧
    Greatest (slab 0 T X) x (s+h)

def Together (T W b : ℝ) (X : AxisZ) : Prop :=
  ∃ y : ℤ, (∀ x ∈ siteWindow 0 W, ScoreIdentity T X x y) ∧
    ∀ m : ℕ, 0 < m → ∀ site : Fin m → ℤ, (∀ i, site i ∈ siteWindow 0 W) →
    ∀ r : Fin m → ℝ,
      (∀ p, Contender (slab 0 T X) (Free site r) b p → Reroute T X p y) ∧
      (∃ p, Chosen T site r true X p) ∧
      ∀ p, Chosen T site r true X p → p.site (centre T) = y

/-- One site works for all the lists at once on the same event. -/
def Common (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) : Prop :=
  ∀ κ ∈ Ioo (0:ℝ) (1/2),
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      P.real {ω | ¬ Together T (S.W (T^(1-κ))) (T^ε) (f ω)} ≤ C*T^(-c)

end TetrominoDeposition.Shells.Selected
