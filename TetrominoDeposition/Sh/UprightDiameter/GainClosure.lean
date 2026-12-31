/-
Le Chen. I10h IV.3, part C: the confined gain on the two-sided axis from the gain event
of IV.1. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.GainMove
public import TetrominoDeposition.Sh.UprightMeet.PanelAxis
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Priced

open Shells
open Cell (AxisZ)
open Diameter (Region)

universe u

/-- **Part C.** The box, the event and its probability are those of the forcing bound at the
cut zero. The product bound and the box laws are not needed. -/
theorem gainFromForce : GainFromForce.{u} := by
  intro move paths S g hS _ _ force Ω _ P _ N hN A H hA hH
  obtain ⟨D,p,t₁,hD,hp,ht,main⟩ := force A H hA hH
  refine ⟨D,p,t₁,hD,hp,ht,fun t h a z => ?_⟩
  intro R
  let I := siteWindow z (A*S.W t)
  let J := siteWindow z (D*S.W t)
  obtain ⟨E,hE⟩ := joined_reads a t (g 0) (-(H*S.B t)) I J
  refine ⟨E,⟨hE.1,fun X hX => (hE.2 X hX).trans gain_joined.symm⟩,
    joined_local le_rfl le_rfl subset_rfl hE,
    joined_increasing (fun X _ => CuttingPlanarity.cutting X) hE R,?_⟩
  obtain ⟨M,hM,hl⟩ := move paths Ω P N hN (a+t)
  have t0 : 0 ≤ t := (hS.t₀_pos.le.trans ht).trans h
  have hc : panel 0 1 t (before (-t)) (before 0) := by
    refine ⟨⟨.inl rfl,.inl rfl,Selected.before_mono (by linarith),?_⟩,?_,?_⟩
    · have := (Diameter.splice_before_lt_after 0).le
      simpa [Anchor.post] using this
    · simp [time,before]
    · simp [time,before]
  refine (main t h 0 _ _ hc z _ (P.prod P) M hM).1.2.trans ?_
  have m : Measurable (sample N) :=
    (Trace.Meet.axis_meas hN).prodMap (Trace.Meet.axis_meas hN)
  rw [measureReal_def,measureReal_def,Measure.map_apply m hE.1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hl,Trace.Meet.axis_support hN] with w hw hr hg
  exact (hE.2 _ hr.1).mpr (gain_moves hw.2 hg)

end TetrominoDeposition.Sh.Upright.Priced
