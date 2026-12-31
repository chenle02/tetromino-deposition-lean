/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Read the ordinary prefix and the last ordinary
continuation of a run on the two sides of zero. The restrictions follow the split of I12e
(UprightWindowsProofOptions). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofInstant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {d : Data} {m : Counts} {o : Cut} {s : Exchange.System} {J : Bool}
  {opt : ZeroOption} {p : History} {c : ℝ}

open Exchange.Windows (early_zero late_zero)

lemma prefix_read (hs : Windows.Admissible (system d m o))
    (hp : (system d m o).Runs opt J p c) :
    ∃ q, path m (pre d.H) (pre (d.atCut m o).r) q ∧
      q.finish = p.site (before 0) + o.2 ∧
      (∃ k, (group d J).site k = q.start ∧ c = (group d J).offer k) ∧
      pay q = pay (p.restrict p.first (before 0)) := by
  let s := system d m o
  obtain ⟨⟨hv,h1,_⟩,ho⟩ := runs.mp hp
  have hb := (cut_faces hs hp).1
  obtain ⟨ha,ht⟩ := (CuttingPlanarity.cutting s.axis).1 p opt hv _ _ hv.1 hb.1
    ⟨le_rfl,hb.2.1,hb.2.2⟩
  have h : Exchange.Windows.Seg s (-s.cut.1) 0 p.start (p.site (before 0))
      (p.restrict p.first (before 0)) :=
    ⟨early_zero.mp ⟨ha.1,ha.2.1.trans h1,ha.2.2⟩,
      CuttingPlanarity.site_initial hv,ht _ ⟨hb.2.1,le_rfl⟩⟩
  obtain ⟨q,hq,he⟩ := Windows.past_of_seg hs le_rfl (Windows.clock_times hs).1.le h
  rw [first_time hs,(Windows.clock_times hs).2.2.2] at hq
  refine ⟨q,hq.1,hq.2.2,?_,he⟩
  rw [hq.2.1]
  exact ticket.mp ho

lemma suffix_le (paths : UprightPaths.{u}) (hs : Windows.Admissible s)
    (hp : s.Runs opt J p c) :
    pay (p.restrict (Shells.after 0) p.last) ≤ Windows.cont s (p.site (Shells.after 0)) := by
  obtain ⟨hv,_,h2⟩ := hp.1
  have ha := (cut_faces hs hp).2
  obtain ⟨hb,_⟩ := (CuttingPlanarity.cutting s.axis).1 p opt hv _ _ ha.1 hv.2.1
    ⟨ha.2.1,ha.2.2,le_rfl⟩
  obtain ⟨q,_,hq,he⟩ := Windows.near_side (X := s.axis) (u := s.rest)
    (i := p.site (Shells.after 0)) (q := p.restrict (Shells.after 0) p.last)
    ⟨late_zero.mp ⟨hb.1,hb.2.1,hb.2.2.trans h2⟩,rfl,rfl⟩
  rw [← he]
  exact WithBot.coe_le_coe.mp (Windows.le_exit paths hs hq)

lemma exit_read (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (i : ℤ) : ∃ q, path m (pre (d.atCut m o).r) (pre 0) q ∧ q.start = i + o.2 ∧
      pay q = Windows.cont (system d m o) i := by
  obtain ⟨j,p,hp,he⟩ := Windows.exit_attained paths hs i
  obtain ⟨q,hq,ha⟩ := Windows.past_of_seg hs (neg_nonpos.mpr hs.time.1.le) le_rfl hp
  rw [(Windows.clock_times hs).2.2.2,show (system d m o).rest - (system d m o).rest =
    -((0:Time):ℝ) by simp] at hq
  exact ⟨q,hq.1,hq.2.1,ha.trans he.symm⟩

lemma cont_read (i : ℤ) :
    Windows.cont (system d m o) i = ((d.atCut m o).data.cont (i+o.2)).unbotD 0 := by
  unfold Windows.cont Windows.data
  rw [show (system d m o).hor.toNNReal = d.H from Real.toNNReal_coe]
  rfl

end TetrominoDeposition.Sh.Upright.Refill.First
