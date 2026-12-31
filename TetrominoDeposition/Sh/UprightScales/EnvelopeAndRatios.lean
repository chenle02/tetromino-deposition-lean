/-
Le Chen. I4a, following SQ1 Q4. Envelope and conditional ratios, Chapter 20. Adapted from
Sh/Scales/EnvelopeAndRatios.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Initialization
public import TetrominoDeposition.Sh.UprightScales.TailBounds
public import TetrominoDeposition.Sh.UprightScales.HeightSaving
public import TetrominoDeposition.Sh.UprightScales.Ratios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Ages.Diagram (tailMomentConstant tailMomentConstant_one)

private lemma derive_ratios (hi : Inputs.{u}) (hn : Clocks P N)
    {g : ℝ → ℝ} {L B h : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}
    (hm : Model.{u} g L ν) (hr : Regular g L B h cap)
    (ht : Terminal.{u} (g 0) B h) : Ratios B h := by
  obtain ⟨hg,hL⟩ := hm.laws Ω P N hn
  obtain ⟨C,c,τ,_,hc,tail⟩ := ht
  let K := tailMomentConstant c (2*C)
  have hK : 1 ≤ K := tailMomentConstant_one _ _
  let d := fun p : ℝ => p*g 0 - Packing.mean P N p
  let U := fun p : ℝ => ∫ ω, Packing.loss (g 0) N p ω ∂P
  let V := fun p : ℝ => Var[Packing.F N p; P]
  have hb (t : ℝ) (ht : 1 ≤ t) (p : ℝ) (hp : p ∈ Icc (0:ℝ) t) :
      U p ≤ K*B t.toNNReal ∧ V p ≤ (K*B t.toNNReal)^2 := by
    have ht' : 1 ≤ t.toNNReal := by simpa only [Real.toNNReal_one] using Real.toNNReal_mono ht
    have he := hr.2.1 _ ht'
    exact Packing.moment_bounds hi.1 hn (tail _ ht').2.1 hc he.2.1
      (zero_lt_one.trans_le he.1) hp.1 (Real.toNNReal_mono hp.2)
  have hm' (p : ℝ) (hp : 0 ≤ p) : Packing.mean P N p ≤ p*g 0 := by
    have h₀ := mean_le hi hn p.toNNReal 0
    rw [hg,Real.coe_toNNReal _ hp] at h₀
    exact h₀
  have hl (p : ℝ) : L p.toNNReal = Packing.mad P N p := (hL _).symm
  have hL₀ (t : Time) : 0 ≤ L t := by
    rw [← hL t]
    exact integral_nonneg fun _ => abs_nonneg _
  have hs (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) : d (p+r) ≤ d p + d r := by
    unfold d
    linarith only [Packing.flat_mean_add hi.1 hn hp hr]
  have hd (p : ℝ) (hp : 0 ≤ p) :
      0 ≤ d p ∧ d p ≤ U p ∧ L p.toNNReal ≤ 2*U p :=
    ⟨sub_nonneg.mpr (hm' p hp),Packing.flat_deficit_short _ hi.1 hn p,
      (hl p).trans_le (Packing.flat_fluct_short _ hi.1 hn (hm' p hp))⟩
  have hjoin (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (n : ℕ) :
      L (n*p+r).toNNReal ≤ 2*Real.sqrt (n*V p+V r) + 2*(n*d p+d r - d (n*p+r)) := by
    rw [hl]
    refine (Packing.flat_fluct_join hi.1 hn hp hr (fun _ _ => flat_two hi.1 hn _) n).trans_eq ?_
    unfold V d
    ring
  obtain ⟨ζ,hζ,hu⟩ := Scalar.height_saving hr.2.1 hK hL₀
    (fun t ht p hp => (hb t ht p hp).1) (fun t ht p hp => (hb t ht p hp).2)
    (fun _ _ hp hr => Packing.flat_shortfall_add (g 0) hi.1 hn hp hr) hs hd hjoin
  have hC : 1 ≤ 2*(1+4*K) := by linarith only [hK]
  exact ⟨_,1,ζ,zero_lt_one.trans_le hC,one_pos,hζ,
    ratios_of_height hm.convex hm.lip hr.1.1 hr.2.1 hC hζ hu⟩

/-- Q4a. Only the second conclusion takes terminal estimates as input. -/
theorem envelopeAndRatios : EnvelopeAndRatios.{u} := by
  intro hi
  constructor
  · obtain ⟨g,L,ν,hm⟩ := common_model hi
    exact ⟨g,L,ν,hm,fun _ hc => regular_scales hi hm hc⟩
  intro g L ν hm B h cap hr ht
  obtain ⟨S,ms,Q,hq,M,hM⟩ := clock_example.{u}
  exact derive_ratios hi hM hm hr ht

end TetrominoDeposition.Sh.UprightScales
