/-
Le Chen. T:sh-order, I10f. Moving a simultaneous shortfall to any ordinary cut. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofFlat
public import TetrominoDeposition.Sh.UprightForceProofViews

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

/-- Uniform on every deterministic two-sided panel. -/
def AxisNarrow (S : Scales) (v : ℝ) : Prop :=
  ∃ h p δ t₁ : ℝ, 0 < h ∧ 0 < p ∧ 0 < δ ∧ S.t₀ ≤ t₁ ∧
    ∀ t, t₁ ≤ t → ∀ a z : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (f : Ω → AxisZ), Slab.World P f →
        p ≤ P.real {ω | Loses a t v (h*S.B t) (siteWindow z (δ*S.W t)) (f ω)}

theorem shortfall {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u})
    (hs : S.Physical g) (hg : Speed.{u} g) (hf : FlatMoments.{u})
    (hpre : Preliminary.{u} S.B) :
    NarrowShortfall.{u} S (g 0) ∧ AxisNarrow.{u} S (g 0) := by
  obtain ⟨c,p,t₀,hc,hp,_,hpt⟩ := point hs hg hpre
  obtain ⟨δ,t₁,hδ,hle,ht₁,hflat⟩ := flat_window hs hf hc hp hpt
  have haxis (t : ℝ) (ht : t₁ ≤ t) (a z : ℝ) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → AxisZ) (hw : Slab.World P f) :
      p/2 ≤ P.real {ω | Loses a t (g 0) (c*S.B t/2) (siteWindow z (δ*S.W t)) (f ω)} := by
    have ht' := hs.t₀_pos.trans_le (ht₁.trans ht)
    let T : Time := ⟨t,ht'.le⟩
    obtain ⟨N,hn,ha⟩ := hw.window paths (a+t)
    refine (hflat Ω P N hn T ht z).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [ha] with ω hω h π hπ hi
    have he : ∀ s ∈ Ico 0 t, ∀ z', Launch (f ω) (a+s) z' ↔
        Launch (Anchor.axis (N ω)) (-t+s) z' := by
      intro s hss z'
      have h := hω.2 (-t+s) (by linarith [hss.2]) z'
      rw [show -t+s+(a+t) = a+s by ring] at h
      exact h.symm
    let q := PanelShift.carry (-t-a) π
    have hq : path (N ω) (Anchor.pre T) (Anchor.pre 0) q := by
      change q.Across (Anchor.axis (N ω)) none (before (-t)) (before (-((0:Time):ℝ)))
      simpa only [NNReal.coe_zero,neg_zero,neg_add_cancel,Diameter.panel] using
        TiltedPanel.move_panel he hπ
    have hmax := ((paths.agreement _ hω.1).2 0 T bot_le π.start).2.2 0
    have hpay : pay q ≤ field N T 0 π.start ω := hmax.2 ⟨q,hq,rfl,by simp [tilted]⟩
    have hd := Diameter.panel_duration (TiltedPanel.move_panel he hπ)
    rw [← Slab.carry_cost (-t-a) (g 0) π,cost,hd]
    have h₁ : c*S.B t/2 < t*g 0 - field N T 0 π.start ω := h π.start hi
    change c*S.B t/2 < g 0*t - pay q
    linarith
  constructor
  · refine ⟨c,p,δ,t₁,hc,hp,hδ,ht₁,?_⟩
    intro Ω _ P _ N hn
    refine ⟨fun t ht => hpt Ω P N hn t (hle.trans ht),?_⟩
    intro t ht e a b hab z E
    refine ⟨loss_test hn _ _ _ _ _,?_⟩
    unfold E
    rw [loss_prob hn hab (hs.t₀_pos.trans_le (ht₁.trans ht))]
    exact haxis _ ht _ _ _ _ _ (Slab.model hn)
  · refine ⟨c/2,p/2,δ,t₁,half_pos hc,half_pos hp,hδ,ht₁,?_⟩
    intro t ht a z Ω _ P _ f hw
    rw [div_mul_eq_mul_div]
    exact haxis t ht a z Ω P f hw

end TetrominoDeposition.Sh.Upright.Forcing
