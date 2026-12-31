/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofStartTail.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Film
public import TetrominoDeposition.Shells.Tilted.StartTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

lemma field_move {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N)
    (t : Time) (h : ℝ) (i : ℤ) :
    IdentDistrib (field N t h i) (field N t h 0) P P := by
  have ha := (anchorLayer.{u}.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hn).1 i
  let F := fun x : AnchorField => (x 0 (Cell.initialWindow t)).2 .output h
  unfold field
  simpa only [F,comp_def,Graphical.shift,anchorField,zero_add] using
    ha.comp (show Measurable F by fun_prop)

theorem start_tail (paths : Facts.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks 1 P N M) (v : ℝ → ℝ) (a h u : ℝ) (z : ℤ) (t : Time) :
    (P.prod P).real {w | ∃ q : History,
      Diameter.panel a t (Prod.map (Cell.stored N M) (Cell.stored N M) w) q ∧ q.start = z ∧
        u < h*q.displacement-III2.cost (v 0) q} ≤ P.real {ω | u < panelExcess N M v h t ω} := by
  obtain ⟨A,ha,hA⟩ := (axis_world hm).window paths (a+t)
  have hid := (field_law ha hm.1 t h z).trans (field_move hm.1 t h z)
  have H : IdentDistrib (fun w => field A t h z w - (t:ℝ)*v 0)
      (panelExcess N M v h t) (P.prod P) P := hid.comp (measurable_id.sub_const _)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (le_of_eq (congrArg ENNReal.toReal (H.measure_mem_eq (measurableSet_Ioi (a := u)))))
  filter_upwards [hA] with w hw hw'
  obtain ⟨q,hq,hs,hu⟩ := hw'
  have he : ∀ s ∈ Ico 0 (t:ℝ), ∀ e, Launch (Prod.map (Cell.stored N M)
      (Cell.stored N M) w) (a+s) e ↔ Launch (Anchor.axis (A w)) (-(t:ℝ)+s) e := by
    intro s h' e
    have h₁ := hw.2 (-(t:ℝ)+s) (by linarith [h'.2]) e
    rw [show -(t:ℝ)+s+(a+(t:ℝ)) = a+s by ring] at h₁
    exact h₁.symm
  have h₁ := (best_panel paths hw.1 (X := Anchor.axis (A w)) rfl t h z).2
    ⟨_,⟨move_panel he hq,hs⟩,rfl⟩
  dsimp only at h₁
  rw [Plane.carry_displacement] at h₁
  have heq : pay (PanelShift.carry (-(t:ℝ)-a) q) = pay q := by
    simpa only [cost,zero_mul,zero_sub,neg_inj] using Plane.carry_cost (-(t:ℝ)-a) 0 q
  rw [heq] at h₁
  rw [cost,Diameter.panel_duration hq] at hu
  change u < score 1 (A w) full z (Cell.initialWindow t) .output h - (t:ℝ)*v 0
  linarith

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
