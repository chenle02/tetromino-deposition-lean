/-
Le Chen. Proof. Move the slab [a, a+t] to the canonical panel (-t, 0) by the finished
time shift of the stored pair, and read there.
-/
module

public import TetrominoDeposition.Shells.SelectedInputs.BaseLaw
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.AxisShift.Quiet
public import TetrominoDeposition.Shells.PanelShift.Closure
public import TetrominoDeposition.Shells.Interior.TwinBest
public import TetrominoDeposition.Shells.Interior.TwinCuts
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.SelectedInputs

open Cell (AxisZ)
open Graphical (Counts Time)
open Selected (Greatest)
open Diameter (panel slab)

/-- Panels whose launches agree after a time shift have the same rewards
from each output site. -/
lemma panel_rewards (M : PanelShift) {X Y : AxisZ} {a a₂ t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (a₂+s) z) (p : History)
    (hp : panel a t X p) : ∃ q, panel a₂ t Y q ∧ q.start = p.start ∧ q.reward = p.reward := by
  obtain ⟨q, hq, hs, -, -, hr, -⟩ := M X Y a a₂ t ht h p hp
  exact ⟨q, hq, hs, hr⟩

/-- With a quiet final face the slab and the panel have the same rewards. -/
lemma slab_of_panel {X : AxisZ} {a t x : ℝ} {i : ℤ} (hc : Cutting X) (ht : 0 < t)
    (hq : ∀ z, ¬ Launch X (a+t) z) (h : Greatest (panel a t X) i x) :
    Greatest (slab a t X) i x := by
  refine Greatest.congr (fun p hp => ?_) (fun q hq' => ?_) h
  · exact ⟨Interior.shut p (a+t), (Interior.shut_panel hq hp).1, rfl, rfl⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := Interior.twin_trim (v := 0) hc ht hq hq'
    exact ⟨_, h1, h2, h4⟩

universe u

theorem physicalHeights : PhysicalHeights.{u} := by
  intro L α hα hFM Ω _ P _ N B hm g f R X
  obtain ⟨K, hK⟩ := hFM
  obtain ⟨Co, hCo, hosc⟩ := Cell.spatialOscillation.{u}.1 K 1 le_rfl
  obtain ⟨Cs, hCsm, hCs, hCP⟩ := axisShift.{u}
  have M : PanelShift := panelShift
  have hs : Measurable g := Cell.stored_meas hm
  have hf : Measurable f := hs.prodMap hs
  have hr : ∀ᵐ w ∂R, RegularAxis (f w) := (L.2.2 α hα Ω P N B hm).mono fun _ k => k.1
  have hmu : R.map f = (P.map g).prod (P.map g) := (Measure.map_prod_map P P hs hs).symm
  refine ⟨max Co 1, le_max_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht a _
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hT : ((t.toNNReal : Time) : ℝ) = t := Real.coe_toNNReal t ht0.le
  have hShm : Measurable (Cs (a+t) 0) :=
    hCsm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have mp : MeasurePreserving (Cs (a+t) 0) (R.map f) (R.map f) := by
    rw [hmu]; exact (hCP α Ω P N B hm (a+t) 0).1
  -- launches of the shifted pair on the canonical panel
  have launch : ∀ Y : AxisZ, RegularAxis Y → ∀ s ∈ Ico 0 t, ∀ z,
      Launch (Cs (a+t) 0 Y) (-t+s) z ↔ Launch Y (a+s) z := by
    rintro Y hY s hs ⟨j, e⟩
    have h := (hCs (a+t) 0 Y hY).2 (-t+s) j e
    rw [add_zero, show -t + s + (a+t) = a + s by ring] at h
    rw [h]
    exact ⟨fun q => q.2, fun q => ⟨by linarith [hs.2], q⟩⟩
  -- the base facts at the age t
  have base := base_ae L.1 hm hr t.toNNReal
  rw [hT] at base
  have hlaw : ∀ i, IdentDistrib (baseReader t i) (X t) (R.map f) P := fun i => by
    have h := base_law L.1 hm hr t.toNNReal i
    rw [hT] at h
    exact h
  have hbo : ∀ (i : ℤ) (m : ℕ), 1 ≤ m → Integrable (baseOsc t m i) (R.map f) ∧
      ∫ Y, baseOsc t m i Y ∂R.map f ≤ Co * Real.sqrt m := fun i m hm1 => by
    have h := base_osc L.1 hm hr t.toNNReal i
      (hosc Ω P _ (hK Ω P N B hm t.toNNReal (by rw [hT]; exact ht)) m hm1 i)
    rw [hT] at h
    exact h
  refine ⟨fun i => baseReader t i ∘ Cs (a+t) 0, ?_, ?_, ?_⟩
  · -- oscillation
    intro i m hm1
    obtain ⟨hint, hle⟩ := hbo i m hm1
    have hZ := (baseOsc_meas t m i).aestronglyMeasurable (μ := R.map f)
    have hZ' : AEStronglyMeasurable (baseOsc t m i) ((R.map f).map (Cs (a+t) 0)) := by
      rw [mp.map_eq]; exact hZ
    refine ⟨baseOsc t m i ∘ Cs (a+t) 0, (mp.integrable_comp hZ).mpr hint, ?_,
      Eventually.of_forall fun Y j hj => baseOsc_bound t hj _⟩
    have e : ∫ Y, (baseOsc t m i ∘ Cs (a+t) 0) Y ∂R.map f = ∫ Y, baseOsc t m i Y ∂R.map f := by
      have := integral_map hShm.aemeasurable hZ'
      rw [mp.map_eq] at this
      exact this.symm
    rw [e]
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · -- measurable, local, with the law of the flat score
    intro i
    refine ⟨(base_meas t i).comp hShm, ?_, ?_⟩
    · intro Y Z hY hZ hYZ
      have hag : ∀ s ∈ Ico 0 t, ∀ z,
          Launch (Cs (a+t) 0 Y) (-t+s) z ↔ Launch (Cs (a+t) 0 Z) (-t+s) z := fun s hs z => by
        rw [launch Y hY s hs z, launch Z hZ s hs z]
        exact hYZ (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ z (mem_univ _)
      refine reader_congr (hCs (a+t) 0 Y hY).1 (hCs (a+t) 0 Z hZ).1 fun r => ⟨?_, ?_⟩
      · rintro ⟨p, hp, hps, hpr⟩
        obtain ⟨q, hq, hqs, hqr⟩ := panel_rewards M ht0.le hag p hp
        exact ⟨q, hq, hqs.trans hps, hqr.trans hpr⟩
      · rintro ⟨p, hp, hps, hpr⟩
        obtain ⟨q, hq, hqs, hqr⟩ :=
          panel_rewards M ht0.le (fun s hs z => (hag s hs z).symm) p hp
        exact ⟨q, hq, hqs.trans hps, hqr.trans hpr⟩
    · have h1 : IdentDistrib (baseReader t i ∘ Cs (a+t) 0) (baseReader t i) (R.map f) (R.map f) :=
        ⟨((base_meas t i).comp hShm).aemeasurable, (base_meas t i).aemeasurable, by
          rw [← Measure.map_map (base_meas t i) hShm, mp.map_eq]⟩
      exact h1.trans (hlaw i)
  · -- the greatest rewards of the slab and of the panel
    have hatt : ∀ᵐ w ∂R, f w ∈ ⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i := by
      filter_upwards [hr, base] with w hw hb
      exact mem_iInter.mpr fun i => attained_of hw (hb i).1
    have hmeas : MeasurableSet (⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i) :=
      MeasurableSet.iInter fun i => attained_meas _ _ i
    have h2 : ∀ᵐ Y ∂R.map f, Y ∈ ⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i :=
      (ae_map_iff hf.aemeasurable hmeas).mpr hatt
    have h3 : ∀ᵐ Y ∂R.map f,
        Cs (a+t) 0 Y ∈ ⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i :=
      mp.quasiMeasurePreserving.ae h2
    have h4 := ae_of_ae_map hf.aemeasurable h3
    filter_upwards [hr, h4, AxisShift.quiet_pair hm (a+t)] with w hw hin hquiet i
    have hreg := (hCs (a+t) 0 (f w) hw).1
    have hgr : Greatest (panel (-t) t (Cs (a+t) 0 (f w))) i
        (baseReader t i (Cs (a+t) 0 (f w))) := greatest_of hreg (mem_iInter.mp hin i)
    have hpan : Greatest (panel a t (f w)) i (baseReader t i (Cs (a+t) 0 (f w))) :=
      Greatest.congr (panel_rewards M ht0.le (launch (f w) hw))
        (panel_rewards M ht0.le fun s hs z => (launch (f w) hw s hs z).symm) hgr
    exact ⟨slab_of_panel (L.2.1 (f w) hw).1 ht0 hquiet.2 hpan, hpan⟩

end TetrominoDeposition.Shells.SelectedInputs
