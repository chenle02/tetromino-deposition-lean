/-
Le Chen. T:sh-order, I12e. Inserted clocks on the ordinary upright axis. Uses
Exchange.WindowsInsert. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofQuiet

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Counts good Time ring)
open Anchor (axis pre)
open Exchange.Windows (insN insert_good)

variable {n : Counts} {l i : ℤ} {r : Time} {e : Bool} {t : ℝ} {s : System}

lemma launch_clock (hn : good n) (e : Bool) :
    Launch (axis n) (-(r:ℝ)) (i,e) ↔ ring n i r ∧ true = e :=
  PassageAgreement.launch_iff (b := full) (u := Cell.storeField (Cell.fieldOf 0 full)) hn.1 e

lemma insert_at (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ ring n a r) (i : ℤ) (e : Bool) :
    Launch (axis (insN l r n)) (-(r:ℝ)) (i,e) ↔ i = l ∧ e = true := by
  rw [launch_clock (insert_good hn hr hq),Ages.Insert.ring_add hn.1 hr hq]
  simp [hq,eq_comm]

lemma insert_off (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ ring n a r) (ht : t ≤ 0)
    (hne : t ≠ -(r:ℝ)) : Launch (axis (insN l r n)) t (i,e) ↔
      Launch (axis n) t (i,e) := by
  obtain ⟨v,rfl⟩ : ∃ v : Time, t = -(v:ℝ) :=
    ⟨(-t).toNNReal,by rw [Real.coe_toNNReal _ (neg_nonneg.mpr ht)]; ring⟩
  have hv : v ≠ r := fun h => hne (by rw [h])
  rw [launch_clock (insert_good hn hr hq),launch_clock hn,Ages.Insert.ring_add hn.1 hr hq]
  simp [hv]

lemma quiet_past (hn : good n) (hq : ∀ a, ¬ ring n a r) (i : ℤ) (e : Bool) :
    ¬ Launch (axis n) (-(r:ℝ)) (i,e) := fun h => hq i ((launch_clock hn e).mp h).1

lemma clock_facts (hs : Admissible s) : 0 < s.rest.toNNReal ∧
    s.rest.toNNReal ≤ s.hor.toNNReal ∧ ∀ i, ¬ ring s.counts i s.rest.toNNReal :=
  ⟨Real.toNNReal_pos.mpr (rest_pos hs),(clock_times hs).2.1,hs.quiet⟩

abbrev inserted (s : System) (l : ℤ) : Counts :=
  insN (l+s.cut.2) s.rest.toNNReal s.counts

lemma good_inserted (hs : Admissible s) (l : ℤ) : good (inserted s l) :=
  insert_good hs.good (clock_facts hs).1 hs.quiet

def Whole (n : Counts) (H : Time) (g : History) : Prop :=
  g.Across (axis n) none (pre H) (before 0)

abbrev near (s : System) (g : History) : ℤ := g.site (pre s.rest.toNNReal) - s.cut.2
abbrev far (s : System) (g : History) : ℤ := g.site (Anchor.post s.rest.toNNReal) - s.cut.2

def Starts (s : System) (J : Bool) (g : History) (c : ℝ) : Prop :=
  offer s J (g.start - s.cut.2) c

end TetrominoDeposition.Sh.Upright.Windows
