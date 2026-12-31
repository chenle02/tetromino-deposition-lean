/-
Le Chen. Cutting and joining sticky slabs at a common site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a p r u q q' : ℝ} {x y z : ℤ}

lemma physical_add (X : Diagram Ω) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    X.physical (a+p) = X.physical a + X.physical p := by
  unfold physical
  rw [add_div,Real.toNNReal_add (div_nonneg ha X.pos.le) (div_nonneg hp X.pos.le)]

lemma slab_start (X : Diagram Ω) (a p : ℝ) :
    (X.slab a p).val.1 = X.physical a := by
  simp only [slab,moveWindow,initialWindow,add_zero]

lemma slab_finish (X : Diagram Ω) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    (X.slab a p).val.2 = X.physical (a+p) :=
  (X.physical_add ha hp).symm

abbrev slabWeight (X : Diagram Ω) (a p : ℝ) (x y : ℤ) (ω : Ω) :=
  passage (X.N ω) (marks (X.B ω)) (X.slab a p).val.1 (X.slab a p).val.2 x y

/-- The launch at the cut belongs to the first slab. -/
lemma slabWeight_cut (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (x y : ℤ) :
    IsGreatest (range fun z => X.slabWeight a p x z ω + X.slabWeight (a+p) r z y ω)
      (X.slabWeight a (p+r) x y ω) := by
  unfold slabWeight
  rw [X.slab_finish ha (add_nonneg hp hr),← add_assoc,slab_start]
  simp only [slab_start,X.slab_finish ha hp,X.slab_finish (add_nonneg ha hp) hr]
  exact cut_max hn (by rw [X.physical_add ha hp]; exact le_self_add)
    (by rw [X.physical_add (add_nonneg ha hp) hr]; exact le_self_add)

/-- An arbitrary common site gives a lower bound on the optimal full reward. -/
lemma HasScore.join (h : X.HasScore a p u x z ω q) (h' : X.HasScore (a+p) r u z y ω q')
    (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ Q, X.HasScore a (p+r) u x y ω Q ∧ q + q' ≤ Q := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  have hle : X.slabWeight a p x z ω + X.slabWeight (a+p) r z y ω ≤
      X.slabWeight a (p+r) x y ω := (slabWeight_cut hn ha hp hr x y).2 ⟨z,rfl⟩
  unfold slabWeight at hle
  rw [hk,hj,← WithBot.coe_add] at hle
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hle))
  rw [← hm,WithBot.coe_le_coe] at hle
  refine ⟨_,⟨m,hm.symm,rfl⟩,?_⟩
  calc
    _ = X.d * ((k+j : ℤ) : ℝ) - X.drift * (p+r) + u * ((x : ℝ) - y) := by
      push_cast
      ring
    _ ≤ _ := add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr hle) X.d_pos.le) le_rfl) le_rfl

/-- At some common site both optimal legs realize the full reward exactly. -/
lemma HasScore.cut (h : X.HasScore a (p+r) u x y ω q)
    (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∃ z b c, X.HasScore a p u x z ω b ∧ X.HasScore (a+p) r u z y ω c ∧ q = b+c := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨z,hz⟩ := (slabWeight_cut hn ha hp hr x y).1
  dsimp only [slabWeight] at hz
  rw [hk] at hz
  obtain ⟨i,hi⟩ := WithBot.ne_bot_iff_exists.mp
    (show X.slabWeight a p x z ω ≠ ⊥ from by
      unfold slabWeight
      intro he
      simp [he] at hz)
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp
    (show X.slabWeight (a+p) r z y ω ≠ ⊥ from by
      unfold slabWeight
      intro he
      simp [he] at hz)
  unfold slabWeight at hi hj
  rw [← hi,← hj,← WithBot.coe_add,WithBot.coe_inj] at hz
  refine ⟨z,_,_,⟨i,hi.symm,rfl⟩,⟨j,hj.symm,rfl⟩,?_⟩
  rw [← hz,Int.cast_add]
  ring

end Diagram

end TetrominoDeposition.Ages
