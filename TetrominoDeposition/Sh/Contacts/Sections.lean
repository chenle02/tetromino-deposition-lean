/-
Le Chen. T:sh-order. Null measurability with the physical observation window.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Observed
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {t : Time} {A B : Sources} {h : ℝ} {a : ℤ}

lemma section_null (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) :
    NullMeasurableSet {r : ℝ | Contact n t r.toNNReal A B a h}
      (volume.restrict (Ioc 0 (t : ℝ))) := by
  obtain ⟨E,mE,hE⟩ := contact_reader hp hs t A B a h
  have m : Measurable (fun r : ℝ => (n,r)) := measurable_const.prodMk measurable_id
  refine (m mE).nullMeasurableSet.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (hE n hn r hr)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma contact_null (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (h : ℝ) (a : ℤ) :
    NullMeasurableSet {z : Ω × ℝ | Contact (N z.1) t z.2.toNNReal A B a h}
      (P.prod (volume.restrict (Ioc 0 (t : ℝ)))) := by
  obtain ⟨E,mE,hE⟩ := contact_reader hp hs t A B a h
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  refine (m mE).nullMeasurableSet.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hn hr
  exact (hE _ hn z.2 hr)

lemma contactTime_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (h : ℝ) :
    AEMeasurable (fun ω => contactTime (N ω) t A B h) P := by
  obtain ⟨f,mf,hf⟩ := earlier_reader hp hs t A B h
  have m : Measurable (fun ω => (N ω,(0 : Time))) := hc.1.prodMk measurable_const
  exact (mf.comp m).aemeasurable.congr ((depth_and_good hc).2.mono fun _ hn => hf _ hn 0)

lemma weight_joint_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) (k : ℕ) :
    AEMeasurable (fun z : Ω × ℝ => weight (N z.1) t A B a h k z.2.toNNReal)
      (P.prod (volume.restrict (Ioc 0 (t : ℝ)))) := by
  obtain ⟨f,mf,hf⟩ := jointWeight_reader hp hs t A B a h k
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  refine (mf.comp m).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hn hr
  exact hf _ hn z.2 hr

end TetrominoDeposition.Sh.Contacts
