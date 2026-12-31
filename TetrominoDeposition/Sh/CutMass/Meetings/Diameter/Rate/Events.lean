/- Le Chen. IV.3(1). The two free events on one clock sample. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.RateTarget
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FixedCutFromInputs
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FreeDiameterFromCut

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Ramp.Rate

open Graphical Shells Anchor Cuts.Parts.Supply.Meetings
open Cuts.Parts.Supply.Site (maximum_eq)

universe u

variable {T : Time} {A : Sources} {s M b w : ℝ}
  {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- A hit on the single sample is a hit at the same finite floor on
the product. The second coordinate supplies all launches up to time zero. -/
lemma interval (hn : Clocks P N) (he : s*M = (T:ℝ)) (A : Sources) (y : ℝ) :
    P.real {ω | Vacancy.maximum (N ω) T A ∈ Icc y (y+b)} ≤
      (P.prod P).real {ω | Cut.Hits (-(T:ℝ)) (s*M) b (Free.layout A)
        (A.offer,y) (Free.sample N ω)} := by
  let U := {ω | Vacancy.maximum (N ω) T A ∈ Icc y (y+b)}
  have hu : (P.prod P) (univ ×ˢ U) = P U := by rw [Measure.prod_prod,measure_univ,one_mul]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine hu.ge.trans (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Cell.search_event hn)] with ω hω h
  refine ⟨Vacancy.maximum (N ω.2) T A,Cut.maximum_iff.mpr ?_,h.2⟩
  obtain ⟨⟨p,hp⟩,hmax⟩ := maximum_eq hω.1 A T
  exact ⟨⟨p,(Free.sample_score he).mpr hp⟩,
    fun q v hq => hmax ⟨q,(Free.sample_score he).mp hq⟩⟩

/-- As in Swap.DiameterRate, the slack test only imposes an upper bound. -/
def separated (T : Time) (A : Sources) (b w : ℝ) : Set Counts :=
  {n | let near := fun p => path n (pre T) (post 0) p ∧
          ∃ v, fromList A p v ∧ Vacancy.maximum n T A - v ≤ b
       ∃ p q, near p ∧ near q ∧
         ∃ c, p.On none c ∧ q.On none c ∧ w < |(p.site c : ℝ) - q.site c|}

/-- Restore the lower slack inequality before using the free mesh bound. -/
lemma separated_le (hn : Clocks P N) :
    P.real {ω | N ω ∈ separated T A b w} ≤ P.real {ω | N ω ∈ Free.bad T A b w} := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Cell.search_event hn] with ω hω h
  have hmax := (maximum_eq hω.1 A T).2
  obtain ⟨p,q,⟨hp,v,hv,ha⟩,⟨hq,u,hu,hb⟩,c,hc,_,hw⟩ := h
  exact ⟨p,q,⟨hp,v,hv,sub_nonneg.mpr (hmax ⟨p,hp,hv⟩),ha⟩,
    ⟨hq,u,hu,sub_nonneg.mpr (hmax ⟨q,hq,hu⟩),hb⟩,c,hc,hw⟩

end TetrominoDeposition.Sh.Ramp.Rate
