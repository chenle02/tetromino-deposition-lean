/-
Le Chen. A part of L:mix-a53: the greatest rewards from all sites on one
slab of the film, as measurable functions of the clocks of that slab. Their joint law is that
of the free scores from zero over the same duration. This is
`Shells/SelectedInputs/HeightsClosure` for one duration, with the law of all sites together in
place of a bound for the oscillation. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Shells.SelectedInputs.HeightsClosure
public import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Contenders

open Cell (AxisZ)
open Graphical (Counts Time)
open Shells
open Shells.Selected (Greatest)
open Shells.SelectedInputs
open Shells.Diameter (panel slab)

universe u

/-- The heights of one slab. -/
theorem slab_heights {α : unitInterval} (hα : 0 < α) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}
    (hm : MarkedClocks α P N B) {t : ℝ} (ht0 : 0 < t) (a : ℝ) :
    let f := Prod.map (Cell.stored N B) (Cell.stored N B)
    ∃ G : ℤ → AxisZ → ℝ,
      (∀ i, Measurable (G i) ∧ (Diameter.Region.mk a (a+t) univ).Local (G i)) ∧
      IdentDistrib (fun Y i => G i Y)
        (fun ω i => Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t.toNNReal ω)
        ((P.prod P).map f) P ∧
      ∀ᵐ ω ∂P.prod P, ∀ i : ℤ, Greatest (slab a t (f ω)) i (G i (f ω)) := by
  intro f
  have L := Shells.lineInput.{u}
  obtain ⟨Cs, hCsm, hCs, hCP⟩ := axisShift.{u}
  have M : PanelShift := panelShift
  have hs : Measurable (Cell.stored N B) := Cell.stored_meas hm
  have hf : Measurable f := hs.prodMap hs
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (f w) := (L.2.2 α hα Ω P N B hm).mono fun _ k => k.1
  have hmu : (P.prod P).map f = (P.map (Cell.stored N B)).prod (P.map (Cell.stored N B)) :=
    (Measure.map_prod_map P P hs hs).symm
  have hT : ((t.toNNReal : Time) : ℝ) = t := Real.coe_toNNReal t ht0.le
  have hShm : Measurable (Cs (a+t) 0) :=
    hCsm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have mp : MeasurePreserving (Cs (a+t) 0) ((P.prod P).map f) ((P.prod P).map f) := by
    rw [hmu]; exact (hCP α Ω P N B hm (a+t) 0).1
  have launch : ∀ Y : AxisZ, RegularAxis Y → ∀ s ∈ Ico 0 t, ∀ z,
      Launch (Cs (a+t) 0 Y) (-t+s) z ↔ Launch Y (a+s) z := by
    rintro Y hY s hs ⟨j, e⟩
    have h := (hCs (a+t) 0 Y hY).2 (-t+s) j e
    rw [add_zero, show -t + s + (a+t) = a + s by ring] at h
    rw [h]
    exact ⟨fun q => q.2, fun q => ⟨by linarith [hs.2], q⟩⟩
  have base := base_ae L.1 hm hr t.toNNReal
  rw [hT] at base
  let H : AxisZ → ℤ → ℝ := fun Y i => baseReader t i Y
  let Z : Ω → ℤ → ℝ := fun ω i =>
    Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 i t.toNNReal ω
  have mH : Measurable H := Measurable.of_eval fun i => base_meas t i
  have mZ : AEMeasurable Z P := aemeasurable_pi_iff.2 fun i =>
    (Cell.same_score (Cell.cell_inputs hm) .output 0 t.toNNReal i).aemeasurable_fst
  refine ⟨fun i => baseReader t i ∘ Cs (a+t) 0, fun i => ⟨(base_meas t i).comp hShm, ?_⟩, ?_, ?_⟩
  · intro Y W hY hW hYW
    have hag : ∀ s ∈ Ico 0 t, ∀ z,
        Launch (Cs (a+t) 0 Y) (-t+s) z ↔ Launch (Cs (a+t) 0 W) (-t+s) z := fun s hs z => by
      rw [launch Y hY s hs z, launch W hW s hs z]
      exact hYW (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ z (mem_univ _)
    refine reader_congr (hCs (a+t) 0 Y hY).1 (hCs (a+t) 0 W hW).1 fun r => ⟨?_, ?_⟩
    · rintro ⟨p, hp, hps, hpr⟩
      obtain ⟨q, hq, hqs, hqr⟩ := panel_rewards M ht0.le hag p hp
      exact ⟨q, hq, hqs.trans hps, hqr.trans hpr⟩
    · rintro ⟨p, hp, hps, hpr⟩
      obtain ⟨q, hq, hqs, hqr⟩ :=
        panel_rewards M ht0.le (fun s hs z => (hag s hs z).symm) p hp
      exact ⟨q, hq, hqs.trans hps, hqr.trans hpr⟩
  · have h1 : IdentDistrib (H ∘ Cs (a+t) 0) H ((P.prod P).map f) ((P.prod P).map f) :=
      ⟨(mH.comp hShm).aemeasurable, mH.aemeasurable, by
        rw [← Measure.map_map mH hShm, mp.map_eq]⟩
    have h2 : IdentDistrib H (H ∘ f) ((P.prod P).map f) (P.prod P) :=
      ⟨mH.aemeasurable, (mH.comp hf).aemeasurable, Measure.map_map mH hf⟩
    have h3 : IdentDistrib (H ∘ f) (fun w : Ω × Ω => Z w.2) (P.prod P) (P.prod P) :=
      IdentDistrib.of_ae_eq (mH.comp hf).aemeasurable
        (base.mono fun w h => funext fun i => (h i).2)
    have mZ' : AEMeasurable Z ((P.prod P).map Prod.snd) := by rw [snd_law]; exact mZ
    have h4 : IdentDistrib (fun w : Ω × Ω => Z w.2) Z (P.prod P) P :=
      ⟨mZ'.comp_measurable measurable_snd, mZ, by
        have e := AEMeasurable.map_map_of_aemeasurable mZ' measurable_snd.aemeasurable
        rw [snd_law] at e
        exact e.symm⟩
    exact ((h1.trans h2).trans h3).trans h4
  · have hatt : ∀ᵐ w ∂P.prod P, f w ∈ ⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i := by
      filter_upwards [hr, base] with w hw hb
      exact mem_iInter.mpr fun i => attained_of hw (hb i).1
    have hmeas : MeasurableSet (⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i) :=
      MeasurableSet.iInter fun i => attained_meas _ _ i
    have h2 : ∀ᵐ Y ∂(P.prod P).map f, Y ∈ ⋂ i : ℤ, attained (before (-t)) (before (-t + t)) i :=
      (ae_map_iff hf.aemeasurable hmeas).mpr hatt
    have h4 := ae_of_ae_map hf.aemeasurable (mp.quasiMeasurePreserving.ae h2)
    filter_upwards [hr, h4, AxisShift.quiet_pair hm (a+t)] with w hw hin hquiet i
    have hgr := greatest_of (hCs (a+t) 0 (f w) hw).1 (mem_iInter.mp hin i)
    have hpan : Greatest (panel a t (f w)) i (baseReader t i (Cs (a+t) 0 (f w))) :=
      Greatest.congr (panel_rewards M ht0.le (launch (f w) hw))
        (panel_rewards M ht0.le fun s hs z => (launch (f w) hw s hs z).symm) hgr
    exact slab_of_panel (L.2.1 (f w) hw).1 ht0 hquiet.2 hpan

end TetrominoDeposition.Mix.Contenders
