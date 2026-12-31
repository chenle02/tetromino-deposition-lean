/-
Le Chen. T:sh-order, I12e. Bounds and attainment for each option. Adapted from
Exchange.WindowsNear. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofSplit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (restrict_twice after_before zero_after early_zero late_zero
  runs_iff layer_before before_iff)

universe u

variable {o : ZeroOption} {p q : History} {s : System} {c e : ℝ} {J : Bool}

lemma rest_pos (hs : Admissible s) : 0 < s.rest := sub_pos.mpr hs.time.2

/-- Every option path scores at most its arrival, its steps at the cut and the continuation. -/
lemma option_le (paths : UprightPaths.{u}) (hs : Admissible s) (hp : s.Runs o J p c) :
    ((c+pay p:ℝ):WithBot ℝ) ≤ arr s J (p.site (before 0)) +
      ((pay (p.restrict (before 0) (Shells.after 0)) + cont s (p.site (Shells.after 0)):ℝ)
        :WithBot ℝ) := by
  obtain ⟨⟨hv,h1,h2⟩,ho⟩ := runs_iff.mp hp
  have hr := rest_pos hs
  have on1 : p.On o (before 0) :=
    ⟨layer_before _ _,h1 ▸ before_iff.mpr (by linarith [hs.time.1]),h2 ▸ before_iff.mpr hr.le⟩
  have on2 : p.On o (Shells.after 0) :=
    ⟨.inr (.inl rfl),on1.2.1.trans zero_after.le,h2 ▸ after_before.mpr hr⟩
  have cA := (CuttingPlanarity.cutting s.axis).1
  obtain ⟨a1,s1⟩ := cA p o hv _ _ hv.1 on1.1 ⟨le_rfl,on1.2.1,on1.2.2⟩
  obtain ⟨a3,s3⟩ := cA p o hv _ _ on2.1 hv.2.1 ⟨on2.2.1,on2.2.2,le_rfl⟩
  have k1 : ((c+pay (p.restrict p.first (before 0)):ℝ):WithBot ℝ) ≤
      arr s J (p.site (before 0)) := by
    refine le_arrival paths hs ho ?_
    exact ⟨early_zero.mp ⟨a1.1,a1.2.1.trans h1,a1.2.2⟩,CuttingPlanarity.site_initial hv,s1 _ ⟨on1.2.1,le_rfl⟩⟩
  obtain ⟨q,k,hq,he⟩ := near_side (X := s.axis) (u := s.rest) (i := p.site (Shells.after 0))
    (q := p.restrict (Shells.after 0) p.last) ⟨late_zero.mp ⟨a3.1,a3.2.1,a3.2.2.trans h2⟩,rfl,rfl⟩
  have k3 := le_exit paths hs hq
  rw [WithBot.coe_le_coe,he] at k3
  have hw := three_pieces hv on1 on2 zero_after.le
  have hle : c + pay p ≤ (c+pay (p.restrict p.first (before 0))) +
      (pay (p.restrict (before 0) (Shells.after 0)) + cont s (p.site (Shells.after 0))) := by
    rw [hw]; linarith
  refine (WithBot.coe_le_coe.mpr hle).trans ?_
  rw [WithBot.coe_add]
  gcongr

/-- Prescribed steps at the cut extend to an option path with the best arrival and
the best continuation. -/
lemma option_build (paths : UprightPaths.{u}) (hs : Admissible s)
    (hq : q.Across s.axis o (before 0) (Shells.after 0))
    (he : arr s J q.start = (e:WithBot ℝ)) :
    ∃ p c, s.Runs o J p c ∧ c + pay p = e + pay q + cont s q.finish ∧
      p.restrict (before 0) (Shells.after 0) = q := by
  have hr := rest_pos hs
  obtain ⟨i',c,q1,ho,hq1,e1⟩ := arrival_attained paths hs
    (by rw [he]; exact WithBot.coe_ne_bot)
  rw [he,WithBot.coe_inj] at e1
  obtain ⟨w1,w2,w3⟩ := hq1
  obtain ⟨j',q3,hq3,e3⟩ := exit_attained paths hs q.finish
  obtain ⟨q4,⟨x1,x2,x3⟩,e4⟩ := far_side hr hq3
  replace w1 := early_zero (o := o).mpr w1
  replace x1 := late_zero (o := o).mpr x1
  obtain ⟨cA,-,cC⟩ := CuttingPlanarity.cutting s.axis
  obtain ⟨j1,-,-,j4⟩ := cC q1 q o w1.1 hq.1 (w1.2.2.trans hq.2.1.symm) w3
  have hf : (q1.join q).finish = q.finish := by
    have y1 := (cA _ o j1.1 q.first q.last hq.1.1 hq.1.2.1
      ⟨by rw [j1.2.1,w1.2.1,hq.2.1]; exact before_iff.mpr (by linarith [hs.time.1]),
        hq.1.2.2.1,le_rfl⟩).2 q.last ⟨hq.1.2.2.1,le_rfl⟩
    rw [j4] at y1
    exact y1.symm
  obtain ⟨z1,-,z3,-⟩ := cC (q1.join q) q4 o j1.1 x1.1 (hq.2.2.trans x1.2.1.symm) (hf.trans x2.symm)
  refine ⟨_,c,runs_iff.mpr ⟨⟨z1.1,?_,?_⟩,?_⟩,?_,?_⟩
  · exact z1.2.1.trans (j1.2.1.trans w1.2.1)
  · exact z1.2.2.trans x1.2.2
  · have : ((q1.join q).join q4).start = i' := w2
    rw [this]; exact ho
  · rw [pay_join,pay_join,e1,e3,e4]; ring
  · have hle : (q1.join q).first ≤ before 0 := by
      rw [j1.2.1,w1.2.1]; exact before_iff.mpr (by linarith [hs.time.1])
    have r := restrict_twice (k := (q1.join q).first) (m := before 0) (n := Shells.after 0)
      (l := Shells.after 0) z1.1 j1.1.1 (.inr (.inl rfl)) (le_of_eq z1.2.1) hle
      zero_after.le le_rfl (by rw [z1.2.2,x1.2.2]; exact after_before.mpr hr)
    rw [← r]
    have r1 : ((q1.join q).join q4).restrict (q1.join q).first (Shells.after 0) = q1.join q := by
      have := z3
      rwa [show (q1.join q).last = Shells.after 0 from hq.2.2] at this
    rw [r1]
    have := j4
    rwa [hq.2.1,hq.2.2] at this

end TetrominoDeposition.Sh.Upright.Windows
