/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Frame. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab grid trials)

universe u

structure Frame where
  S : Scales
  v : ℝ
  a : ℝ
  T : ℝ
  s : ℝ
  c : Layer
  u : ℝ
  t : ℝ
  m : ℕ
  K : ℝ
  R : ℝ
  w : ℝ
  L : ℝ
  G : ℝ

namespace Frame

variable (F : Frame)

abbrev W := F.S.W F.t
abbrev b := F.S.B F.t
def boxes := grid F.G
def tests := trials F.m F.R F.W
def box (j : ℤ) : Region :=
  ⟨F.u,F.u+F.m*F.t,siteWindow (j*F.R) (3*F.R)⟩

def leads (f : Price) (floor : Option ℝ) (j : ℤ) :=
  Leads F.a F.T f (F.box j) floor F.b

def bridge (f : Price) (floor : Option ℝ) (j : ℤ) (i : ℕ × ℤ) :=
  Bridge F.a F.T f (F.box j) floor F.b (F.u+i.1*F.t) F.t
    (siteWindow (j*F.R+i.2*F.W) ((F.K+4)*F.W)) (F.v*F.t+(F.K+5)*F.b)

/-- The two possible reasons to compare scores at the cut. -/
def failure {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ) :=
  match floor with
  | some z => Hits F.a F.T (F.S.B F.s) l (r,z)
  | none => WideAt F.a F.T (F.S.B F.s) F.w F.c l r

def usable (X : AxisZ) : Prop :=
  ∀ p : ℕ → History, (∀ j < F.m, panel (F.u+j*F.t) F.t X (p j)) →
    (∀ j, j+1 < F.m → (p j).finish = (p (j+1)).start) →
    ⌊((p 0).start:ℝ)/F.W⌋ ∈ F.boxes →
    (∑ j ∈ Finset.range F.m, cost F.v (p j)) ≤ F.m*F.b →
    ∃ J : Finset ℕ, J ⊆ Finset.range F.m ∧ F.m ≤ 2*J.card ∧
      ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ F.K*F.W ∧ -(F.K*F.b) ≤ cost F.v (p j)

def controlled (f : Price) (X : AxisZ) : Prop :=
  ∀ p, Contender (slab F.a F.T X) f (F.S.B F.s) p →
    RangeCost F.S F.v F.s F.L p

structure Ready : Prop where
  s_pos : 0 < F.s
  t_ge : F.s ≤ F.t
  one : 1 ≤ F.m
  sB : 0 < F.S.B F.s
  W_pos : 0 < F.W
  wide : 2*F.W ≤ F.R
  small : 6*F.R ≤ F.w
  slack : 4*F.S.B F.s ≤ F.b
  range_le : F.L*F.S.W (F.m*F.t) ≤ F.R
  cost_le : F.L*F.S.B (F.m*F.t) ≤ F.m*F.b
  left : F.a ≤ F.u
  right : F.u+F.m*F.t ≤ F.a+F.T
  cut : F.c ∈ Icc (before F.u) (after (F.u+F.m*F.t))
  layer : IsLayer none F.c
  G_ge : 1 ≤ F.G

end Frame

end TetrominoDeposition.Sh.Ramp.Cut
