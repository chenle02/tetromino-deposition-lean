/-
Le Chen. A1 for pairs, Chapter 20. Adapted from Shells/Diameter/Control and
Sh/CutMass/FreeMotionFromCosts.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.CostScale
public import TetrominoDeposition.Sh.PanelBands.Sample
public import TetrominoDeposition.Shells.Interior.SpatialLaw
public import TetrominoDeposition.Shells.Variables.Exponents

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.PanelLayers

open Graphical Shells
open Shells.Variables (Scales)

universe u

/-- One exception bound covers all pairs and prices in the given window.
The scale ratio is fixed before the duration and the sample space. -/
theorem ordinary (slabs : AnchorSlabCosts.{u}) {g : ℝ → ℝ} {S : Scales}
    (hg : Cuts.Speed.{u} g) (hs : S.Physical g) (K e A : ℝ)
    (hK : 1 ≤ K) (he : 0 < e) (hA : 1 ≤ A) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, S.t₀ ≤ s → M ≤ s → ∀ a : ℝ, ∀ y : ℤ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
      (P.prod P).real {ω | ∃ p : History, p.start ∈ siteWindow y (K*S.W (s*M)) ∧
        p.finish ∈ siteWindow y (K*S.W (s*M)) ∧
        Near (PanelBands.sample N ω) (before a) (after (a+s*M)) (g 0) (S.B s) p ∧
        ¬ RangeCost S (g 0) s (M^e) p} ≤ M^(-A) := by
  obtain ⟨even,B₀,hB,oneSlab⟩ := slabs g S hg hs
  obtain ⟨J,hJ,hr⟩ := Variables.large_J hs B₀
  obtain ⟨ε,hε,hε',hsmall⟩ := Variables.small_eps hJ
  obtain ⟨F,C,k,hF,hC,hk,cost⟩ := oneSlab ε ⟨hε,hε'⟩
  obtain ⟨C',p,n,hC',_,_,control⟩ :=
    controlled hs hF even hB hJ hr hε hsmall (K := 2*K) (by linarith) hC hk
  filter_upwards [eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    cost_scale hK hA (hC.trans hC') he p,
    cost_scale hK hA (hC.trans hC') zero_lt_one n] with M hc hlog hp hn
  intro s hbase hm a y Ω _ P _ N hN
  have hM := hC.trans hc
  have hs₀ := hs.t₀_pos.trans_le hbase
  have hT := le_mul_of_one_le_right hs₀.le hM
  have hT' := hbase.trans hT
  have hu : 1 ≤ (A+1)*Real.log M :=
    one_le_mul_of_one_le_of_one_le (hA.trans (le_add_of_nonneg_right zero_le_one)) hlog
  rw [Real.rpow_one] at hn
  obtain ⟨E,_,_,hE,use⟩ := cost (s*M) (hs.t₀_ge.trans hT') a y _ hu Ω P N hN
  refine le_trans ?_ (hE.trans (Diameter.control_noise (zero_lt_one.trans_le hM) hc))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have marked := Anchor.full_marked hN
  filter_upwards [(PanelBands.gridData hN).reg,Interior.quiet_line marked a,
    Interior.quiet_line marked (a+s*M)] with ω hX ha hb
  rintro ⟨q,h₁,h₂,hq,hbad⟩ hω
  have slab := use (PanelBands.sample N ω) hX (fun z => ⟨ha z,hb z⟩) hω
  have run := control a (s*M) y _ _ hT' hu (CuttingPlanarity.cutting _) slab
  exact hbad (run.pair hs hK hbase hT
    (by rw [mul_div_cancel_left₀ _ hs₀.ne']; exact hn.trans hm)
    (by rw [mul_div_cancel_left₀ _ hs₀.ne']; exact hp) h₁ h₂ hq)

end TetrominoDeposition.Sh.PanelLayers
