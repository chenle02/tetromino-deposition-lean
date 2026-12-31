/-
Le Chen. When a filling is exact: the good set of X06 by its conditions on launches, and
the point with a given pair of views. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsTarget
public import TetrominoDeposition.Exchange.MatchAxis
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Cell (AxisZ Copies Horizon fillAt Tag)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {b : Horizon}

/-- The clauses of `Shells.AxisShift` for one translation, as in X06. -/
def Translates (C : ℝ → ℤ → AxisZ → AxisZ) : Prop :=
  ∀ a d X, RegularAxis X → RegularAxis (C a d X) ∧
    ∀ t i e, Launch (C a d X) t (i,e) ↔ t ≠ 0 ∧ Launch X (t+a) (i+d,e)

lemma launch_zero {X : AxisZ} (hX : RegularAxis X) (k : Tag) : ¬ Launch X 0 k := by
  rw [Fresh.launch_jump hX, ite_eq_right (lt_irrefl _)]
  intro h
  simpa using h.1

/-- One translated clock with given launches. -/
lemma lift_one (hC : Translates C) (a : ℝ) (d : ℤ) (W : Clock) (hW : ∀ k, ¬ Launch W.1 (-a) k) :
    ∃ X : Clock, C a d X = W ∧ ∀ k, ¬ Launch X.1 a k := by
  have h := hC (-a) (-d) W.1 W.2
  refine ⟨⟨C (-a) (-d) W, h.1⟩, ?_, ?_⟩
  · have h' := hC a d _ h.1
    refine Match.axis_ext h'.1 W.2 fun t ⟨i, e⟩ => ?_
    rw [h'.2, h.2]
    have e1 : t + a + -a = t := by ring
    have e2 : i + d + -d = i := by ring
    rw [e1, e2]
    refine ⟨fun k => k.2.2, fun k => ⟨?_, ?_, k⟩⟩
    · rintro rfl
      exact launch_zero W.2 _ k
    · intro h0
      have : t = -a := by linarith
      exact hW _ (this ▸ k)
  · rintro ⟨i, e⟩ k
    have := ((h.2 a i e).1 k).2
    rw [add_neg_cancel] at this
    exact launch_zero W.2 _ this

/-- Every clean pair of regular views at given cuts is the view of a good point. -/
theorem lift_pair (op : Operations C A G swap fill) (hC : Translates C) (o : Cut × Cut)
    (W : Clock × Clock) (hW : Clean (o.1.1-A) (o.2.1-A) (values W)) :
    ∃ z ∈ G, z.1 = o ∧ view C A z = values W := by
  obtain ⟨X, h1, h2⟩ := lift_one hC (o.1.1-A) o.1.2 W.1 fun k => (hW.1 k).1
  obtain ⟨Y, h3, h4⟩ := lift_one hC (o.2.1-A) o.2.2 W.2 fun k => (hW.1 k).2.2.2
  have hv : view C A (o, X, Y) = values W := Prod.ext h1 h3
  exact ⟨(o, X, Y), (op.clean _).2 ⟨fun k => ⟨h2 k, h4 k⟩, by rw [hv]; exact hW⟩, rfl, hv⟩

/-- A filling is exact exactly when the filled view is regular and clean. -/
theorem fill_exact (op : Operations C A G swap fill) (hC : Translates C)
    {z : Pairs} (hz : z ∈ G) (v : Clock × Clock) :
    view C A (fill b z v) = fillAt b (view C A z) (values v) ↔
      ∃ W : Clock × Clock, values W = fillAt b (view C A z) (values v) ∧
        Clean (z.1.1.1-A) (z.1.2.1-A) (values W) := by
  constructor
  · intro h
    have hy := (op.fill_good b z v hz).1
    refine ⟨(⟨_, (hC _ _ _ (fill b z v).2.1.2).1⟩, ⟨_, (hC _ _ _ (fill b z v).2.2.2).1⟩), h, ?_⟩
    have := ((op.clean _).1 hy).2
    rw [(op.cuts b z v).2] at this
    exact this
  · rintro ⟨W, h1, h2⟩
    obtain ⟨y, hy, h3, h4⟩ := lift_pair op hC z.1 W h2
    rw [op.exact b z y v hz hy h3.symm (h4.trans h1), h4, h1]

end TetrominoDeposition.Exchange.Radii
