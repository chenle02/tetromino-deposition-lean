/-
Le Chen. Visibility of the two trajectory tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylProbe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ}
  {p q : Ω → History} {a T h l : ℝ}

lemma look_close (hY : Measurable Y) (hp : Observed Y p) (hq : Observed Y q) :
    Visible Y (fun w => cylClose a T h (Y w) (p w) (q w)) := by
  apply Visible.all
  intro i
  have hc := probe_read (before a) (after (a+T)) i
  refine Visible.imp (Visible.of_meas ((hc.inside _ _).preimage hY)) ?_
  have hd := measurable_of_countable (fun i : ℤ × ℤ => |(i.1:ℝ)-i.2|)
  exact Visible.of_meas (measurableSet_le
    (hd.comp ((hp.site _ hc).prodMk (hq.site _ hc))) measurable_const)

def cylOften (a T l : ℝ) (X : AxisZ) (p q : History) : Prop :=
  ∃ n : ℕ, ∀ r : ℚ, (r:ℝ) ∈ Icc a (a+T) →
    (r:ℝ)+l-1/(n+1:ℝ) ≤ a+T → cylMeet a T r ((r:ℝ)+l-1/(n+1:ℝ)) X p q

lemma look_often (hY : Measurable Y) (hp : Observed Y p) (hq : Observed Y q) :
    Visible Y (fun w => cylOften a T l (Y w) (p w) (q w)) := by
  refine Visible.ex fun n => Visible.all fun r => Visible.imp (Visible.const _) ?_
  refine Visible.imp (Visible.const _) (Visible.ex fun x => Visible.ex fun j => ?_)
  have hc := probe_read (before x) (after (a+T)) j
  exact Visible.and (Visible.of_meas ((hc.1.comp hY) measurableSet_Ioo))
    (Visible.and (Visible.of_meas (hc.ordinary.preimage hY))
      (Visible.and (Visible.of_meas ((hc.inside _ _).preimage hY))
        (Visible.of_meas (measurableSet_eq_fun (hp.site _ hc) (hq.site _ hc)))))

lemma cyl_often_iff {X : AxisZ} {p q : History} (hX : RegularAxis X)
    (hp : slab a T X p) (hq : slab a T X q) (hl : 0 < l) :
    MeetIn a T l p q ↔ cylOften a T l X p q := by
  rw [cyl_meet_test hl]
  exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun hr =>
    forall_congr' fun _ => cyl_meet_iff hX hp hq hr.1

end TetrominoDeposition.Shells.Interior
