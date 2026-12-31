/-
Le Chen. T:sh-order, I12e. The rightmost sites and the rational interval in the inserted
test. Adapted from Exchange.WindowsMeeting. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofLater

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Time)
open Exchange.Windows (sup_iff)

universe u

variable {s : System}

def pos (s : System) (l : ℤ) (J : Bool) (v : Time) : ℤ :=
  sSup (sites s J (inserted s l) v)

lemma insert_test (paths : UprightPaths.{u}) (hs : Admissible s) (l : ℤ) :
    Bar.insEvent s.counts s.hor.toNNReal s.hor (uprightOffers s.list) s.cut (l+s.cut.2) ↔
      Meets (arr s true) (arr s false) (cont s) l := by
  have hr := rest_pos hs
  have fr (J : Bool) (m : ℤ) := sup_iff (m := m)
    (fun w => win_front (w := w) (l := l) (J := J) paths hs)
    (front_finite hs l J) (front_nonempty paths hs l J)
  obtain ⟨r1,h1,k1⟩ := win_back paths hs l true
  obtain ⟨r2,h2,k2⟩ := win_back paths hs l false
  have q1 := fr true 0
  have q2 := fr false 1
  rw [zero_add] at q1
  rw [add_comm 1] at q2
  change (pos s l true s.rest.toNNReal = s.cut.2 ∧ pos s l false s.rest.toNNReal = s.cut.2+1 ∧
    ∃ e : ℚ, (0:ℝ) < e ∧ ∀ q : ℚ, s.rest - (e:ℝ) < q → 0 < (q:ℝ) → (q:ℝ) < s.rest →
      pos s l true (q:ℝ).toNNReal = pos s l false (q:ℝ).toNNReal) ↔ _
  unfold Meets
  refine and_congr q1 (and_congr q2 ?_)
  set r := s.rest.toNNReal
  have hrr : (r:ℝ) = s.rest := Real.coe_toNNReal _ hr.le
  have back_at (v : Time) (hv : max r1 r2 < v) (hv' : v < r) :
      pos s l true v = pos s l false v ↔
      ∃ m, IsGreatest (back (arr s true) (cont s) l) m ∧
        IsGreatest (back (arr s false) (cont s) l) m := by
    have b1 (m : ℤ) := sup_iff (m := m) (k1 v ((le_max_left _ _).trans_lt hv) hv')
      (back_finite hs l true) (back_nonempty paths hs l true)
    have b2 (m : ℤ) := sup_iff (m := m) (k2 v ((le_max_right _ _).trans_lt hv) hv')
      (back_finite hs l false) (back_nonempty paths hs l false)
    constructor
    · intro e
      refine ⟨pos s l true v - s.cut.2,(b1 _).mp (sub_add_cancel _ _).symm,
        (b2 _).mp (e.symm.trans (sub_add_cancel _ _).symm)⟩
    · rintro ⟨m,m1,m2⟩
      exact ((b1 m).mpr m1).trans ((b2 m).mpr m2).symm
  have hm : ((max r1 r2 : Time):ℝ) < s.rest := by
    rw [← hrr]; exact NNReal.coe_lt_coe.mpr (max_lt h1 h2)
  have conv {q : ℚ} (h0 : ((max r1 r2 : Time):ℝ) < q) (h3 : (q:ℝ) < s.rest) :
      max r1 r2 < (q:ℝ).toNNReal ∧ (q:ℝ).toNNReal < r :=
    ⟨Real.lt_toNNReal_iff_coe_lt.mpr h0,(Real.toNNReal_lt_toNNReal_iff hr).mpr h3⟩
  constructor
  · rintro ⟨e,he,hq⟩
    obtain ⟨q,g1,g2⟩ := exists_rat_btwn (max_lt hm (show s.rest - (e:ℝ) < s.rest by linarith))
    have g3 := (le_max_left _ _).trans_lt g1
    obtain ⟨c1,c2⟩ := conv g3 g2
    exact (back_at _ c1 c2).mp (hq q ((le_max_right _ _).trans_lt g1)
      ((NNReal.coe_nonneg _).trans_lt g3) g2)
  · intro hh
    obtain ⟨e,g1,g2⟩ := exists_rat_btwn (sub_pos.mpr hm)
    refine ⟨e,g1,fun q q1 _ q3 => ?_⟩
    obtain ⟨c1,c2⟩ := conv (q := q) (by linarith) q3
    exact (back_at _ c1 c2).mpr hh

end TetrominoDeposition.Sh.Upright.Windows
