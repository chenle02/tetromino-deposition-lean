/- Le Chen. I12b sharp. The deterministic box, and measurability of the count on good clocks. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Core
public import TetrominoDeposition.Exchange.CutsMoments

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Data} {D : ℝ}

lemma measured (hr : Readers) (hN : Clocks P N) (d : Data) (D : ℝ) :
    AEStronglyMeasurable (d.count D ∘ N) P := by
  obtain ⟨E,hE,he⟩ := hr.1 d (d.slack D)
  have h := (measurable_measure_prodMk_right (μ := Measure.count) hE).ennreal_toReal.comp hN.1
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [(Graphical.depth_and_good hN).2] with ω hm
  have e : (fun x => (x, N ω)) ⁻¹' E = d.pairs (d.slack D) (N ω) :=
    Set.ext (he (N ω) hm).2
  exact congrArg (fun U => (Measure.count U).toReal) e

lemma count_enorm (hr : Readers) {m : Counts} (hm : Graphical.good m) :
    ‖d.count D m‖ₑ = Measure.count (d.pairs (d.slack D) m) := by
  obtain ⟨_,_,he⟩ := hr.1 d (d.slack D)
  rw [← ofReal_norm,Data.count,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal]
  rw [Ne,Measure.count_apply_eq_top]
  intro h
  exact h (he m hm).1

lemma in_box {m : Counts} {K J A : ℝ} (hs : d.Sizes m K J)
    (h1 : ¬ d.early D (1/2) m) (h2 : K+J ≤ A*d.H+d.H)
    {q : ℤ × ℤ} (hq : q ∈ d.pairs (d.slack D) m) :
    q ∈ pairBox (d.n^(1/2:ℝ)) (d.H:ℝ) ((A+1)*(d.H:ℝ)) := by
  have hlo : d.n^(1/2:ℝ) ≤ q.1 := by
    exact (not_le.mp fun h => h1 ⟨q,hq,by rw [show (1-1/2:ℝ) = 1/2 by norm_num]; exact h⟩).le
  obtain ⟨t,ht,ht',e,p,_,hp,_,he,_⟩ := hq
  obtain ⟨_,_,hscr,_⟩ := hp.2
  change scored (Free d.list.site d.list.offer) p _ at hscr
  obtain ⟨_,⟨_,_,⟨k,hk,_⟩,_,_⟩,_⟩ := hscr
  have hst : d.starts p.start := .inr ⟨k,hk.symm⟩
  obtain ⟨hi,hl,hu⟩ := onLayer (d := d) ht' e
  have hK : |(q.2:ℝ)| ≤ K := by
    refine hs.1.2 ⟨p,hp.1,hst,atLayer d t e,
      ⟨hi,hp.1.2.1.le.trans hl,hu.trans_eq hp.1.2.2.symm⟩,?_⟩
    rw [← he]; rfl
  obtain ⟨_,_,_,_,_,_,_,_,hj⟩ := hs.2.1
  have hj' : 0 ≤ J := by rw [hj]; positivity
  exact mem_pairBox.mpr ⟨⟨hlo,ht.1.trans ht'.2.le⟩,by linarith⟩

end TetrominoDeposition.Sh.Upright.Cuts.B2
