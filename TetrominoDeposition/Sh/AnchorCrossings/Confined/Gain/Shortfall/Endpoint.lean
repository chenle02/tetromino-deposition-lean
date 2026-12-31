/- Le Chen. IV.1. A measurable event for all starts in a full bin. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ReturnTarget
public import TetrominoDeposition.Sh.Duration.Uniform
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Confined.Shortfall

open Graphical Shells
open Shells.Variables (Scales)

universe u

/-- Choose the constants on the original clock space. The event on
count records can then be used with any other realization of the law. -/
lemma initial (q9 : AnchorSpatialMoments.{u}) (q10 : AnchorInverseScale.{u})
    {g : ℝ → ℝ} {S : Scales} (hg : Cuts.Speed.{u} g) (hs : S.Physical g)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) :
    ∃ δ T c : ℝ, 0 < δ ∧ S.t₀ ≤ T ∧ 0 < c ∧ ∀ t : Time, T ≤ (t:ℝ) →
      ∃ E : Set Counts, MeasurableSet E ∧ c ≤ P.real (N ⁻¹' E) ∧
        ∀ n ∈ E, good n → ∀ i : ℤ, |(i:ℝ)| ≤ S.W t →
          run 1 n full 0 0 t i ≤ (t:ℝ)*g 0 - δ*S.B t := by
  obtain ⟨g',b,⟨hr,_,_,hb,_⟩,C,c,t₀,hC,hc,_,_,_,ν,hν,_,hpast,hV⟩ := q10
  obtain ⟨⟨d,_,K,hd,_,_,hK,hflat,hprof,_⟩,_⟩ := q9
  have he : g' = g := (hV Ω P N hn).1.symm.trans (funext (hg Ω P N hn))
  subst g'
  have hm : Duration.MeanBound.{u} (g 0) := by
    intro X _ μ _ M hM t
    obtain ⟨hi,hu,_⟩ := ((Slab.III2.speed hg).2.2.2 X μ M hM).2 0
    exact ⟨hi t 0,hu t⟩
  obtain ⟨l,D,t₁,hl,_,_,H⟩ :=
    Duration.heights hC hc hd hK hflat hprof hν hpast hm hb
      (fun X _ μ _ M hM => (hV X μ M hM).2)
  obtain ⟨δ,η,T,hδ,hη,hT,_,hA⟩ :=
    Duration.penalty_shortfall hn hC hc (hV Ω P N hn).2.1 hK hflat hl H hm hb
  obtain ⟨p,hp,_,hbound⟩ := hA 1 le_rfl
  refine ⟨δ,max S.t₀ T,p,hδ,le_max_left _ _,hp,?_⟩
  intro t ht
  have ht' := (le_max_right _ _).trans ht
  have hpos := zero_lt_one.trans_le (hT.trans ht')
  have heq : S.B t = b t := (hr t hpos).2.2 _ (hs.pos _ hpos) (hs.inverse _ hpos)
  let J := {i : ℤ | |(i:ℝ)| ≤ 1 * b t ^ 2}
  let R := fun x y : ℤ => (t:ℝ)*g 0 - δ*b t - η*|(x:ℝ)-y| / b t
  refine ⟨Duration.endpointEvent t J R,Duration.endpointEvent_meas ..,?_,?_⟩
  · refine (hbound t ht').trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [Cell.search_event hn] with ω hw h
    exact (Duration.endpointEvent_iff hw.1 t J R).mpr h
  · intro n hE hgood i hi
    have hi' : i ∈ J := by
      change |(i:ℝ)| ≤ S.B t ^ 2 at hi
      change |(i:ℝ)| ≤ 1 * b t ^ 2
      rwa [one_mul,← heq]
    obtain ⟨x,hx⟩ := Duration.run_attained hgood t i
    have h := (Duration.endpointEvent_iff hgood t J R).mp hE i hi' x _ hx
    rw [heq]
    exact h.trans (sub_le_self _ (div_nonneg (mul_nonneg hη.le (abs_nonneg _))
      (hr _ hpos).1.le))

end TetrominoDeposition.Sh.Crossing.Confined.Shortfall
