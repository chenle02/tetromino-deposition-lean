/-
Le Chen. P:sh-chord. The finite-time part of the envelope controls its least constant.
Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Least
public import TetrominoDeposition.Cell.ChordSavingHalve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Saving

open Graphical Cell Cell.Chord

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {a c o κ : ℝ}

/-- On one marked model, bound the multiplier uniformly in the
regularization. -/
lemma multiplier (hmean : MarkMeanTail.{w}) (hbias : MarkBiasBound.{w})
    (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    (ha : 0 < a) (hc' : 0 < c) (hκ : κ < chordClock μ)
    (hmargin : Margin (centred (velocity P N B) o) a κ c) :
    ∃ H : ℕ, 2040000 ≤ (H:ℝ) ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
      K ∈ markUsable P N B o (powers H K ζ) a (momentOrder H) := by
  obtain ⟨C,hC,hm⟩ := hmean μ hμ o a κ c ha hc' hκ
  obtain ⟨H,hM,hB,hH,hsave⟩ :=
    (hm.and ((hbias μ hμ o a κ c ha hc' hκ).and (small_factor hC))).exists
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hM.and hB)
  refine ⟨H,hH,?_⟩
  have hH' : 204000 ≤ (H:ℝ) := by linarith only [hH]
  have hv₀ : (powers H 1 1).Valid := powers_valid hH' le_rfl one_pos le_rfl
  have hq : 0 < momentOrder H := by
    have := (range_order hH le_rfl one_pos le_rfl).moment
    linarith only [this]
  obtain ⟨D,hD,hd⟩ := Envelope.markPower Speed.comparison hμ hc o ha hv₀.hδ hq
  obtain ⟨_,_,_,_,_,_,hb⟩ := comparison.{w} hμ (U:=|o|+a) (by positivity)
  let X := max 1 Y
  have hX : 1 ≤ X := le_max_left _ _
  refine ⟨max 1 (D*longScale (powers H 1 1).δ X),le_max_left _ _,fun ζ hz hz' => ?_⟩
  have hh : (powers H 1 ζ).Valid := powers_valid hH' le_rfl hz hz'
  have hv := Track.convex (speed_convex hc .output) o
  refine bounded (h := powers H 1 ζ) (Y := X) hh hq (le_max_left _ _) ?_ ?_
    (Envelope.nonempty Speed.comparison hμ hc o hh ha hq)
  · intro t ht hy w hw z x hx
    refine (hd t ht w hw z x hx).trans (Real.rpow_le_rpow ?_ ?_ hq.le)
    · exact div_nonneg (mul_nonneg hD.le (Real.rpow_nonneg t.coe_nonneg _)) hx.le
    · refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hx.le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.coe_nonneg hy
        (by linarith only [hv₀.hδ])) hD.le
  · intro k hk t ht hy w hw z x hx
    have hP : (powers H k ζ).Valid := powers_valid hH' hk.1 hz hz'
    have ht' : Y ≤ (t:ℝ) := (le_max_right _ _).trans hy
    obtain ⟨hi,_,_,htail⟩ := (hY t ht').1 t rfl Ω P N B hc hmargin k ζ hk.1 hz hz' hk w hw
    have hbias := (hY t ht').2 t rfl Ω P N B hc hmargin k ζ hk.1 hz hz' hk w hw
    have hlow := (hb Ω P N B hc (o+w)
      ((abs_add_le _ _).trans (add_le_add_right hw.le _)) 0 t).2.1
    have hε : (powers H k ζ).ε ≤ 1/2 := by linarith only [hP.room,hP.hδ]
    have hroot := (Slope.scale_solution hP hv hw ht le_rfl).2
    rw [one_mul] at hroot
    have hs := same_score hc .output (o+w) t z
    have hset : MeasurableSet {y : ℝ | x < |y-(t:ℝ)*velocity P N B (o+w)|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hs' := congrArg ENNReal.toReal (hs.measure_mem_eq hset)
    refine (le_of_eq hs').trans ?_
    refine Cell.ChordSaving.halve (Slope.envelope_controlled hP hv hw ht) hε hroot.symm hq (hsave _ hε)
      (m := ∫ f, scoreFromZero N B .output (o+w) 0 t f ∂P) ?_ htail hx
    rw [abs_sub_comm,abs_of_nonneg hlow]
    exact hbias

end TetrominoDeposition.Sh.Link.Centring.Saving
