/-
Le Chen. Simultaneous estimates on the first absolute centered moment and both
standard deviations. Book, Chapter 20 and E:sh-variance-4.
-/
module

public import TetrominoDeposition.Sh.Duration.GradientLower
public import TetrominoDeposition.Sh.Duration.GradientIncrement
public import TetrominoDeposition.Sh.Duration.Moment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Duration

open Graphical Cell.FixedVariance
universe u

/-- The mean used in the shortfall argument and the common speed.
Only the E1 projection for the first moment at slope zero is used here. -/
def MeanBound (v : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time,
    Integrable (anchorScore N t 0 0) P ∧ anchorMean P N t 0 ≤ (t:ℝ)*v

lemma heights {C c t₀ v d : ℝ} {b K : ℝ → ℝ} {ν : Measure (Profile ℝ)}
    (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q)
    (hflat : AnchorFlatMoments.{u} K) (hprof : AnchorProfileMoments.{u} d K)
    (hν : AnchorAttains.{u} 0 ν) (hpast : CommonPast.{u} 0 ν)
    (hm : MeanBound.{u} v) (hb : Tendsto b atTop atTop)
    (hlaw : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → AnchorInverseTails P N v b C c t₀ ∧
        AnchorGradientBound P N ν b C t₀) :
    ∃ c₁ C₁ t₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ t₁ ∧ Heights.{u} b c₁ C₁ t₁ := by
  let r := d / (4*C)
  let l := d*r/4
  let D := √(2 * weight (2*C) c)
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 < l := by unfold l; positivity
  have hD : 0 < D := by
    have := zero_lt_one.trans_le (weight_one (2*C) c)
    unfold D
    positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((hb.eventually (eventually_ge_atTop (1/r))).and
      (hb.eventually (eventually_ge_atTop (√(4*(K 2)^2)/l))))
  refine ⟨l,3*D,max 1 (max t₀ T),hl,by positivity,le_max_left _ _,?_⟩
  intro Ω _ P _ N hN t ht
  obtain ⟨ht₁,htm⟩ := max_le_iff.mp ht
  obtain ⟨ht₀,ht'⟩ := max_le_iff.mp htm
  have htpos : 0 < t := by exact_mod_cast zero_lt_one.trans_le ht₁
  obtain ⟨hrb,hlb⟩ := hT t ht'
  have hbt : 0 < b t := (by positivity : 0 < 1/r).trans_le hrb
  obtain ⟨htail,hgrad⟩ := hlaw Ω P N hN
  have hi := (hm Ω P N hN t).1
  have hlo : l * b t ≤ anchorMad P N t 0 :=
    anchorMad_lower hN hν hpast hprof hgrad hd hC t ht₀ hbt ((div_le_iff₀' hr).mp hrb) hi
  obtain ⟨hi₂,hu⟩ := site_second hN htail hC hc t ht₀ hbt hi
  obtain ⟨mF,habs,hup⟩ := anchor_sandwich hbt hi.aemeasurable hi₂ hu
  change anchorMad P N t 0 ≤ _ at habs
  change _ ≤ D * b t at hup
  obtain ⟨hiD,hD₂⟩ := off_axis hK hflat hN t htpos
  obtain ⟨mH,hDist⟩ := column_distance mF hiD hD₂
  have he := abs_le.mp (hDist.trans ((div_le_iff₀' hl).mp hlb))
  have hstd := hlo.trans habs
  have hu' : D * b t ≤ 3*D * b t := by nlinarith [mul_pos hD hbt]
  refine ⟨mF,mH,hlo,habs.trans (hup.trans hu'),hstd,hup.trans hu',?_,?_⟩
  · unfold column
    linarith only [he.1,hstd]
  · unfold column
    linarith only [he.2,hstd,hup]

end TetrominoDeposition.Sh.Duration
