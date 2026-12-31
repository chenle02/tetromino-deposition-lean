/- Le Chen. D1–D3, IV.1. Replace raw path events by measurable sets on regular clocks. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Law
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Target
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Costs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {f : Ω → AxisZ}

/-- On a regular axis the measurable singleton test is exactly the raw
return event. Thus their probabilities agree even for outer measure. -/
lemma return_odds (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (a s v r : ℝ) (z : ℤ) :
    odds (P.map f) a s v r {z} {z} =
      P.real {w | ∃ p : History, Endpoints (f w) none (before a) (before (a+s)) z z p ∧
        cost v p ≤ r} := by
  have hr := odds_reads a s v r {z} {z}
  rw [odds, map_measureReal_apply mf hr.1]
  refine measureReal_congr ?_
  filter_upwards [reg] with w hw
  refine (hr.2 _ hw).trans ?_
  constructor
  · intro h
    obtain ⟨p,⟨hp,-⟩,hi,hj,hc⟩ := h z rfl z rfl
    exact ⟨p,⟨hp,hi,hj⟩,hc⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,hc⟩ i hi' j hj'
    rw [Set.mem_singleton_iff.mp hi', Set.mem_singleton_iff.mp hj']
    exact ⟨p,⟨hp,fun _ _ => mem_univ _⟩,hi,hj,hc⟩

variable [IsProbabilityMeasure P]

/-- If all the requested connections exist outside E, the complement
of the measurable test has probability at most the outer measure of E. -/
lemma outer_quarter (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    {a s v r : ℝ} {I J : Set ℤ} {E : Set Ω} (he : P.real E ≤ 1/2)
    (h : ∀ w, w ∉ E → Links a s v r I J univ (f w)) :
    1/2 ≤ odds (P.map f) a s v r I J := by
  have hm : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have hr := odds_reads a s v r I J
  have hc : (P.map f).real (links_read a s v r I J univ).chooseᶜ ≤ 1/2 := by
    rw [map_measureReal_apply mf hr.1.compl]
    refine le_trans ?_ he
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [reg] with w hw hx
    by_contra hw'
    exact hx ((hr.2 _ hw).mpr (h w hw'))
  rw [probReal_compl_eq_one_sub hr.1] at hc
  unfold odds
  linarith

/-- Confine all witnesses after joining. Pay for a single failure of
the comparison on the entire slab, independently of the number of pairs. -/
lemma allPairs_bound (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    {S : Scales} {v a t D q : ℝ} {z : ℤ} {E : Set Ω} (he : P.real E ≤ q/8)
    (h : q/4 ≤ odds (P.map f) a t v (-S.B t) (siteWindow z (S.W t)) (siteWindow z (S.W t)))
    (hrange : ∀ w, RegularAxis (f w) → w ∉ E → ∀ p : History,
      panel a t (f w) p → p.start ∈ siteWindow z (S.W t) → cost v p ≤ -S.B t →
      p.Confined none (siteWindow z (D*S.W t))) :
    q/8 ≤ P.real {w | AllPairs S v D t a z (f w)} := by
  let I := siteWindow z (S.W t)
  have hr := odds_reads a t v (-S.B t) I I
  have h₁ : q/4 ≤ P.real {w | AllPairs S v D t a z (f w)} + P.real E := by
    refine h.trans (le_trans ?_ (measureReal_union_le _ _))
    rw [odds, map_measureReal_apply mf hr.1]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [reg] with w hw hx
    by_cases hE : w ∈ E
    · exact .inr hE
    refine .inl ?_
    intro i hi j hj
    obtain ⟨p,⟨hp,-⟩,h₁,h₂,hc⟩ := (hr.2 _ hw).mp hx i hi j hj
    exact ⟨p,⟨hp,h₁,h₂⟩,hrange w hw hE p hp (h₁.symm ▸ hi) hc,hc⟩
  linarith

end TetrominoDeposition.Sh.Crossing.Confined.Gain
