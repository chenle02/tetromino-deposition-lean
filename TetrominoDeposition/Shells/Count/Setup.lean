/-
Le Chen. The buffer around a counted centre and the support of the change. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.Charge
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

def entrance (r : ℝ) (z : Centre) := before (z.1-2*r)
def exitLayer (r : ℝ) (z : Centre) := after (z.1+2*r)

structure Room (N r : ℝ) (z : Centre) : Prop where
  pos : 0 < r
  low : 0 ≤ z.1-8*r
  high : z.1+8*r ≤ N

lemma Room.inside (hr : Room N r z) (hp : whole N X p) :
    p.Within (entrance r z) (exitLayer r z) := by
  rw [History.Within,hp.2.1,hp.2.2]
  exact ⟨window_start (show 0 ≤ z.1-2*r by linarith [hr.low,hr.pos]),
    window_stop (show z.1-2*r ≤ z.1+2*r by linarith [hr.pos]),
    window_stop (show z.1+2*r ≤ N by linarith [hr.high,hr.pos])⟩

structure Raised (z : Centre) (b W : ℝ) (X Y : AxisZ) : Prop where
  old : RegularAxis X
  new : RegularAxis Y
  cutOld : Cutting X
  cutNew : Cutting Y
  replay : Replay X Y
  mono : ∀ t w, Launch X t w → Launch Y t w
  extra : ∀ t w, Launch Y t w → ¬ Launch X t w →
    t ∈ Ioo z.1 (z.1+b) ∧ w.1 ∈ siteWindow z.2 W

structure Good (v r B W C : ℝ) (z : Centre) (b L h : ℝ) (X Y : AxisZ) : Prop
    extends Raised z b W X Y where
  positive : 0 < B
  width : 2 ≤ W
  large : 10 ≤ C
  span : b ≤ r/2
  level : 2*(100*C)*B ≤ h
  upper : h ≤ L
  required : Common.Requirements v B W (100*C) z.1 z.2 b L h Y
  quiet : ∀ w, ¬ Launch X (z.1-2*r) w

lemma Good.unit (g : Good v r B W C z b L h X Y) : 0 < C*B :=
  mul_pos (by linarith [g.large]) g.positive

lemma Good.height (g : Good v r B W C z b L h X Y) : 200*(C*B) ≤ h := by
  linarith only [g.level]

lemma Good.place (g : Good v r B W C z b L h X Y) (hr : 0 < r)
    (ht : time a ∈ Icc z.1 (z.1+b)) (hi : i ∈ siteWindow z.2 (W+1)) :
    InBox r W z (time a) i :=
  ⟨⟨ht.1,by linarith [ht.2,g.span]⟩,
    le_trans (show |(i:ℝ)-z.2| ≤ W+1 from hi) (by linarith [g.width])⟩

lemma Good.silent (g : Good v r B W C z b L h X Y) (hr : 0 < r) :
    ∀ w, ¬ Launch Y (z.1-2*r) w := by
  intro w hw
  have hl := (g.extra _ _ hw (g.quiet _)).1.1
  linarith

end TetrominoDeposition.Shells.Count
