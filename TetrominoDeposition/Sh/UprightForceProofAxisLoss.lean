/-
Le Chen. T:sh-order, I10f. Moving the shortfall of a full bin to any deterministic time.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofWider
public import TetrominoDeposition.Sh.UprightForceProofRare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

theorem axis_loss {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u}) (hS : S.Physical g)
    (h : Wide.{u} S (g 0)) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} (hw : Slab.World P f) : AxisLoss P f S (g 0) := by
  obtain ⟨δ,t₁,hδ,ht₁,hwide⟩ := h
  obtain ⟨c,hc,hprob⟩ := hwide 1 le_rfl
  refine ⟨δ,t₁,c,hδ,hc,?_⟩
  intro t ht a y
  have ht' := hS.t₀_pos.trans_le (ht₁.trans ht)
  let T : Time := ⟨t,ht'.le⟩
  have hp : panel 0 1 t (Anchor.pre T) (Anchor.pre 0) :=
    ⟨Anchor.span_pre bot_le,by change -t = _; simp,rfl⟩
  obtain ⟨N,hn,ha⟩ := hw.window paths (a+t)
  refine (hprob t ht _ _ _ hp y Ω P N hn).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [ha] with ω hω h π hπ hi
  have he : ∀ s ∈ Ico 0 t, ∀ z, Launch (f ω) (a+s) z ↔
      Launch (Anchor.axis (N ω)) (-t+s) z := by
    intro s hs z
    have eq := hω.2 (-t+s) (by linarith [hs.2]) z
    rw [show -t+s+(a+t) = a+s by ring] at eq
    exact eq.symm
  have hq : path (N ω) (Anchor.pre T) (Anchor.pre 0) (PanelShift.carry (-t-a) π) := by
    change History.Across _ (Anchor.axis (N ω)) none (before (-t)) (before (-((0:Time):ℝ)))
    simpa only [NNReal.coe_zero,neg_zero,neg_add_cancel,Diameter.panel] using
      TiltedPanel.move_panel he hπ
  rw [← Slab.carry_cost (-t-a) (g 0) π]
  exact (h _ hq hi (fun _ _ => mem_univ _)).le

end TetrominoDeposition.Sh.Upright.Forcing
