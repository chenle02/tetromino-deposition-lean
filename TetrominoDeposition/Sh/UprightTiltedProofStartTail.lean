/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Move a panel to
negative ages and translate its prescribed start to zero. Adapted from
Shells.Tilted.StartTail.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofFilm
public import TetrominoDeposition.Shells.Tilted.StartTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

lemma field_move {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N)
    (t : Time) (h : ℝ) (i : ℤ) :
    IdentDistrib (field N t h i) (field N t h 0) P P := by
  have hi := (Cell.same_score (physicalInputs Ω P N hn bar (.inr rfl))
    .output (4*h) t i).comp (measurable_id.div_const 4)
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hi.aemeasurable_fst ?_).symm
    (hi.trans (IdentDistrib.of_ae_eq hi.aemeasurable_snd ?_))
  · filter_upwards [Cell.search_event hn] with ω hw
    exact ((barConversion.2 (N ω) hw.1).2.2.2 hw.2 i (Cell.initialWindow t) .output h).symm
  · filter_upwards [Cell.search_event hn] with ω hw
    exact ((barConversion.2 (N ω) hw.1).2.2.2 hw.2 0 (Cell.initialWindow t) .output h).symm

theorem start_tail (paths : UprightPaths.{u}) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks 1 P N M) (v : ℝ → ℝ) (a h u : ℝ) (z : ℤ) (t : Time) :
    (P.prod P).real {w | ∃ q : History,
      Diameter.panel a t (Prod.map (Cell.stored N M) (Cell.stored N M) w) q ∧ q.start = z ∧
        u < h*q.displacement-Upright.cost (v 0) q} ≤ P.real {ω | u < barExcess N M v h t ω} := by
  obtain ⟨A,ha,hA⟩ := (axis_world hm).window paths (a+t)
  have hid := (field_law ha hm.1 t h z).trans (field_move hm.1 t h z)
  have H : IdentDistrib (fun w => field A t h z w - (t:ℝ)*v 0)
      (barExcess N M v h t) (P.prod P) P := hid.comp (measurable_id.sub_const _)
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
  rw [Slab.carry_displacement] at h₁
  have heq : pay (PanelShift.carry (-(t:ℝ)-a) q) = pay q := by
    simpa only [cost,zero_mul,zero_sub,neg_inj] using Slab.carry_cost (-(t:ℝ)-a) 0 q
  rw [heq] at h₁
  rw [cost,Diameter.panel_duration hq] at hu
  change u < score (3/4) (A w) full z (Cell.initialWindow t) .output h - (t:ℝ)*v 0
  linarith

end TetrominoDeposition.Sh.Upright.TiltedPanel
