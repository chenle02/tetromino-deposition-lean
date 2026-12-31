/-
Le Chen. A vacancy-paying interface is itself counted. Book, Chapter 20,
E:sh-variance-8.
-/
module

public import TetrominoDeposition.Sh.Spatial.PartsTarget
public import TetrominoDeposition.Sh.Lower.TieBoundGate
public import TetrominoDeposition.Sh.Contacts.Maxima
public import TetrominoDeposition.Sh.Contacts.Order
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.AnchorMoment.Gains

open Graphical

variable {x : Counts} {t s : Time} {n : ℕ} {a i : ℤ}

lemma peak (hx : good x) (hst : s ≤ t) (n : ℕ) (a : ℤ) :
    IsGreatest (range (total x t s n a)) (optimum x t n a : WithBot ℝ) := by
  have one (j : ℤ) : Contacts.classBest x t [(j,0)] = AnchorTest.free x t j := by
    simp [Contacts.classBest, Contacts.continuation, AnchorTest.free]
  have e : optimum x t n a = Contacts.jointBest x t [(0,0)] [(n,0)] a := by
    rw [Contacts.jointBest, one, one, add_comm _ (a:ℝ)]
    rfl
  rw [e]
  exact Contacts.jointBest_cut pathMaxima scoreMaxima hx hst (by simp) (by simp) a

/-- The guard and the contact identify the very same boundary. Hence the
two boundary sites are candidates for charging a bad gradient. -/
lemma boundary_counted (hx : good x) (hst : s ≤ t) (hn : 1 ≤ n)
    (hi : total x t s n a i = ↑(optimum x t n a))
    (hg : 0 < gainAt (arrival x t s n a) (AnchorTest.free x s))
    {h : ℝ} (hc : contact x t s n a h) :
    ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤
      total x t s n a (cut (arrival x t s n a)) ∧
    ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤
      total x t s n a (cut (arrival x t s n a) + 1) := by
  let p := arrival x t s n a
  let k := cut p
  have guard : left (p k) ∧ (p (k+1)).1 < (p (k+1)).2 := by
    by_contra he
    change 0 < gainAt p _ at hg
    rw [gainAt, ite_eq_right he] at hg
    exact lt_irrefl _ hg
  obtain ⟨j,hj,hj'⟩ := hc
  have hm := Contacts.arrivalMonge pathMaxima hx hst (Lower.tie_separated hn)
  have ej : j = k := hm.opposite_unique hj (Or.inl ⟨guard.1.1,guard.1.2,guard.2⟩)
  have aux (v : ℤ) (hv : total x t s n a i ≤ total x t s n a v + (h : WithBot ℝ)) :
      ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a v := by
    rw [hi] at hv
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := h))).mp
    rwa [← WithBot.coe_add, sub_add_cancel]
  subst j
  exact ⟨aux _ (hj' i).1, aux _ (hj' i).2⟩

end TetrominoDeposition.Sh.AnchorMoment.Gains
