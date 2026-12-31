/- Le Chen. IV.3. Relate the failure probabilities on one and two samples. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Sample
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Shells.Diameter

universe u

variable {S : Scales} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v s M d w : ℝ} {T : Time} {A : Sources}

def bad (T : Time) (A : Sources) (b w : ℝ) : Set Counts :=
  {n | ∃ p q, Near T A b n p ∧ Near T A b n q ∧
       ∃ c, p.On none c ∧ w < |(p.site c:ℝ)-q.site c|}

lemma one_of_two (hn : Clocks P N) (he : s*M = (T:ℝ)) :
    P.real {ω | N ω ∈ bad T A (S.B s) w} ≤
      (P.prod P).real {ω | ∃ c, Ramp.WideAt (-(T:ℝ)) (s*M) (S.B s) w c
        (layout A) A.offer (sample N ω)} := by
  let D := {ω | N ω ∈ bad T A (S.B s) w}
  have hh : (P.prod P) (univ ×ˢ D) = P D := by rw [Measure.prod_prod,measure_univ,one_mul]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine hh.ge.trans (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Cell.search_event hn)]
    with ω hω hx
  obtain ⟨p,q,hp,hq,c,hc,hw⟩ := hx.2
  have hu := (on_path hq.1 hc.1 (by rw [← hp.1.2.1,← hp.1.2.2]; exact hc.2))
  exact ⟨c,p,q,(sample_contender he hω.1).mpr hp,(sample_contender he hω.1).mpr hq,hc,hu,hw⟩

lemma two_of_one (hn : Clocks P N) (he : s*M = (T:ℝ))
    {E : Set Ω} (hr : ∀ ω ∈ E, ∀ p, Near T A (S.B s) (N ω) p →
      Ramp.RangeCost S v s (M^(Diameter.eta S d)) p) :
    (P.prod P).real {ω | Ramp.Uncontrolled S v (-(T:ℝ)) s M d
      (layout A) A.offer (sample N ω)} ≤ P.real Eᶜ := by
  have hh : (P.prod P) (univ ×ˢ Eᶜ) = P Eᶜ := by rw [Measure.prod_prod,measure_univ,one_mul]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono_ae ?_) hh.le
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Cell.search_event hn)]
    with ω hω hx
  obtain ⟨p,hp,hu⟩ := hx
  exact ⟨mem_univ _,fun h => hu (hr _ h _ ((sample_contender he hω.1).mp hp))⟩

omit [IsProbabilityMeasure P] in
lemma clean {b K : ℝ} (h : P.real {ω | N ω ∈ bad T A b w} ≤ K) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ K ∧
      ∀ ω ∈ E, ∀ p q, Near T A b (N ω) p → Near T A b (N ω) q →
        ∀ c, p.On none c → |(p.site c:ℝ)-q.site c| ≤ w := by
  let U := {ω | N ω ∈ bad T A b w}
  refine ⟨(toMeasurable P U)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rwa [compl_compl,Measure.real,measure_toMeasurable]
  · intro ω hω p q hp hq c hc
    exact le_of_not_gt fun hw => hω (subset_toMeasurable P U ⟨p,q,hp,hq,c,hc,hw⟩)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Free
