/-
Le Chen. I8b. Book, Chapter 20. Pass from I7's sum over all sites to the cut of the two
labels.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Units

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion

open Graphical Upright Bar
open BarTest (free)

variable {x : Counts} {s t : Time} {n : ℕ} {a i : ℤ}

lemma left_iff (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) :
    labAt x edgeMarks s t (offers n) a i = some true ↔ left (arrival x t s n a i) := by
  rw [labAt,joint_arrival hx hst n a,left_arrival hx hst n a,right_arrival hx hst]
  simp only [cells_eq_bot,strict.lt_iff_lt]
  unfold left joint
  split_ifs with h h'
  · have h1 := (le_max_left _ _).trans h.le
    simp [le_bot_iff.mp h1]
  · simp [h'.not_ge]
  · have he := le_of_not_gt h'
    rw [max_eq_left he] at h
    simp [he,h]

lemma right_iff (hx : good x) (hst : s ≤ t) (n : ℕ) (a i : ℤ) :
    labAt x edgeMarks s t (offers n) a i = some false ↔
      (arrival x t s n a i).1 < (arrival x t s n a i).2 := by
  rw [labAt,joint_arrival hx hst n a,left_arrival hx hst n a,right_arrival hx hst]
  simp only [cells_eq_bot,strict.lt_iff_lt]
  unfold joint
  split_ifs with h h'
  · have he := le_bot_iff.mp ((le_max_right _ _).trans h.le)
    simp [he]
  · simp [h']
  · simp [h']

lemma is_cut (hx : good x) (hst : s ≤ t) (hn : 1 ≤ n)
    (hl : left (arrival x t s n a i))
    (hr : (arrival x t s n a (i+1)).1 < (arrival x t s n a (i+1)).2) :
    i = cut (arrival x t s n a) := by
  have hm := IntegerContacts.arrivalMonge pathMaxima hx hst (tie_separated hn a)
  refine (IsGreatest.csSup_eq ⟨hl,?_⟩).symm
  intro j hj
  have h : j < i + 1 := hm.winners_ordered hj.1 hj.2 hr
  omega

lemma away (hx : good x) (hst : s ≤ t) (hn : 1 ≤ n)
    (hi : i ≠ cut (arrival x t s n a)) :
    tieGain x s t (offers n) a i = 0 := by
  rw [tieGain]
  dsimp only
  split
  · next h => exact (hi (is_cut hx hst hn ((left_iff hx hst n a i).mp h.1)
      ((right_iff hx hst n a (i+1)).mp h.2))).elim
  · rfl

lemma collapse (hx : good x) (hst : s ≤ t) (hn : 1 ≤ n) (a : ℤ) :
    (∑' i, ENNReal.ofReal (tieGain x s t (offers n) a i)) =
      ENNReal.ofReal 4 * ENNReal.ofReal (gainAt x t s n a) := by
  let k := cut (arrival x t s n a)
  rw [tsum_eq_single k (fun i hi => by rw [away hx hst hn hi, ENNReal.ofReal_zero]),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold gainAt
  dsimp only
  split
  · unfold k offers; ring
  · next h =>
      change ¬ (left (arrival x t s n a k) ∧
        (arrival x t s n a (k+1)).1 < (arrival x t s n a (k+1)).2) at h
      simp only [tieGain,left_iff hx hst,right_iff hx hst,ite_eq_right h,mul_zero]

end TetrominoDeposition.Sh.UprightSpatial.Moments.Insertion
