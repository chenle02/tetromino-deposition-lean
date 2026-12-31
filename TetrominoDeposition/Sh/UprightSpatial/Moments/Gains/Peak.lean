/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/Peak.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

variable {x : Counts} {t s : Time} {n : ℕ} {a i : ℤ}

lemma peak (hx : good x) (hst : s ≤ t) (n : ℕ) (a : ℤ) :
    IsGreatest (range (total x t s n a)) (optimum x t n a : WithBot ℝ) := by
  have e : optimum x t n a = IntegerContacts.jointBest x t [(0,0)] [(n,(a:ℝ)/4)] 0 := by
    simp [optimum,IntegerContacts.jointBest,IntegerContacts.classBest,
      IntegerContacts.continuation,BarTest.free,add_comm]
  rw [e]
  exact IntegerContacts.jointBest_cut pathMaxima scoreMaxima hx hst (by simp) (by simp) 0

/-- The guard and the contact identify the very same boundary. Hence the
two boundary sites are candidates for charging a bad gradient. -/
lemma boundary_counted (hx : good x) (hst : s ≤ t) (hn : 1 ≤ n)
    (hi : total x t s n a i = ↑(optimum x t n a))
    (hg : 0 < gainAt x t s n a)
    {h : ℝ} (hc : contact x t s n a h) :
    ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤
      total x t s n a (cut (arrival x t s n a)) ∧
    ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤
      total x t s n a (cut (arrival x t s n a) + 1) := by
  let p := arrival x t s n a
  let k := cut p
  have guard : left (p k) ∧ (p (k+1)).1 < (p (k+1)).2 := by
    by_contra he
    change 0 < gainAt x t s n a at hg
    rw [gainAt, ite_eq_right he] at hg
    exact lt_irrefl _ hg
  obtain ⟨j,hj,hj'⟩ := hc
  have hm := IntegerContacts.arrivalMonge pathMaxima hx hst (tie_separated hn a)
  have ej : j = k := hm.opposite_unique hj (Or.inl ⟨guard.1.1,guard.1.2,guard.2⟩)
  have aux (v : ℤ) (hv : total x t s n a i ≤ total x t s n a v + (h : WithBot ℝ)) :
      ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a v := by
    rw [hi] at hv
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := h))).mp
    rwa [← WithBot.coe_add, sub_add_cancel]
  subst j
  exact ⟨aux _ (hj' i).1, aux _ (hj' i).2⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
