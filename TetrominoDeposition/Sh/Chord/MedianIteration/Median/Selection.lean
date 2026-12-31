/-
Le Chen. P:sh-chord A4a. Choosing a tail for a convex centred speed. The small-set bounds use
A1 and A2-ENV on both sides of the median. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.RampsTarget
public import TetrominoDeposition.Sh.EnvelopeProof
public import TetrominoDeposition.Cell.RampSetup

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.Median

open Graphical Cell Cell.Chord

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {H : TailParameters} {b : Bool} {v B : ℝ → ℝ} {F : Ω → ℝ}
  {a w X c D q r m z A C S : ℝ}

/-- Data controlling the scores, retained when the same score law is realized on a new space. -/
structure Source (P : Measure Ω) (F : Ω → ℝ) (m q r S : ℝ) : Prop where
  meas : AEMeasurable F P
  median : isMedian P F m
  context : ∃ (H : TailParameters) (v : ℝ → ℝ) (a w s c : ℝ),
    H.Valid ∧ ConvexOn ℝ univ v ∧ |w| < a ∧ 1 ≤ s ∧
    8 ≤ q ∧ 1 ≤ r ∧ S = heightScale H v a w s r ∧
    admits P (fun ω => F ω-c) H v a w s q

variable {F' : Ω' → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma Source.copy (hs : Source P F m q r S) (he : IdentDistrib F' F Q P) :
    Source Q F' m q r S := by
  obtain ⟨H,v,a,w,s,c,hH,hv,hw,ht,hq,hr,hS,h₁⟩ := hs.context
  refine ⟨he.aemeasurable_fst,⟨?_,?_⟩,H,v,a,w,s,c,hH,hv,hw,ht,hq,hr,hS,?_⟩
  · exact hs.median.1.trans_eq (congrArg ENNReal.toReal
      (he.measure_mem_eq (measurableSet_Iic (a:=m)))).symm
  · exact hs.median.2.trans_eq (congrArg ENNReal.toReal
      (he.measure_mem_eq (measurableSet_Ici (a:=m)))).symm
  intro x hx
  have hu : MeasurableSet {y : ℝ | x < |y-c|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (congrArg ENNReal.toReal (he.measure_mem_eq hu)).trans_le (h₁ x hx)

lemma scoreMoment (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (ht : 1 ≤ X) (hq : 8 ≤ q)
    (hr : 1 ≤ r) (hf : AEMeasurable F P) (hm : isMedian P F m)
    (hu : admits P (fun ω => F ω-c) H v a w X q) :
    |m-c| ≤ 2*heightScale H v a w X 1 ∧
      Thin P (fun ω => F ω-m) (r^(-q)) q (heightScale H v a w X r) := by
  have h := slopeMoment slopeScales H hH v hv a w X q ((abs_nonneg _).trans_lt hw)
    hw ht hq Ω P _ (hf.sub aemeasurable_const) hu
  obtain ⟨h₁,h₂,h₃⟩ := h.2 (m-c) (Or.inr (shift_median hm c))
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right] at h₂ h₃
  exact ⟨h₁,(memLp_two_iff_integrable_sq
    (hf.sub aemeasurable_const).aestronglyMeasurable).mpr h₂,h₃ r hr⟩

lemma Source.thin (hs : Source P F m q r S) :
    Thin P (fun ω => F ω-m) (r^(-q)) q S := by
  obtain ⟨H,v,a,w,s,c,hH,hv,hw,ht,hq,hr,rfl,h₁⟩ := hs.context
  exact (scoreMoment hH hv hw ht hq hr hs.meas hs.median h₁).2

lemma Source.ramp (hs : Source P F m q r S)
    (b : Bool) (hz : 0 < z) (hq : 8 ≤ q) :
    Thin P (rampTail b m z q ∘ F) (r^(-q)) q S :=
  hs.thin.dominate ((ramp_meas b m z q).comp_aemeasurable hs.meas)
    (fun ω => ramp_dom b m (F ω) hz hq)

omit [IsProbabilityMeasure P] in
lemma copyRamp (hs : Source P F m q r S) (he : IdentDistrib F' F Q P)
    (hz : 0 < z) (hq : 8 ≤ q)
    (h : sideMass P F b m ((1-1/q)*z) ≤ Real.exp 8*r^(-q)) :
    RareRamp Q (rampTail b m z q ∘ F') (r^(-q)) q S := by
  refine ⟨(hs.copy he).ramp b hz hq,(active_bound Q F' b m z q).trans ?_⟩
  have hm : Measurable (fromMedian b m) := by
    cases b <;> unfold fromMedian <;> simp <;> fun_prop
  have hh := he.measure_mem_eq (measurableSet_lt
    (measurable_const (a:=(1-1/q)*z)) hm)
  exact (congrArg ENNReal.toReal hh).trans_le h

lemma levelOfFailure (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (ht : 1 ≤ X) (hq : 8 ≤ q)
    (hA : 1 ≤ A) (ht' : 3*A*D ≤ X^H.δ)
    (h₁ : heightScale H v a w X 1 ≤ longScale H.δ X)
    (hl : losesMedian P F m q A (envelope H v a w X))
    (hc : CeilingLaw P F m q (D*longScale H.δ X)) :
    ∃ (b : Bool) (z r : ℝ), Relevant H v a w X r ∧
      rampLevel P F (envelope H v a w X) b m z q r A (Real.exp 8)
        (heightScale H v a w X r) := by
  have hf := Slope.envelope_controlled hH hv hw ht
  obtain ⟨b,z,r,hs⟩ := choose_level hf hq hA hl hc
  refine ⟨b,z,r,⟨hw,h₁,hs.large,hs.relevant hH hw ht (by linarith) hA ht' hc⟩,
    hs.pos,hs.law,hs.top,hs.first,hs.second hf (by linarith [hH.room,hH.hδ]) hA,?_⟩
  intro i hi
  simpa only [hs.law] using band_level hf hs.pos hq hs.top hi

lemma selectLevel (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (ht : 1 ≤ X) (hq : 100 ≤ q)
    (hA : 1 ≤ A) (hD : 0 < D) (ht' : 3*A*(4+2*D) ≤ X^H.δ)
    (hf : AEMeasurable F P) (hm : isMedian P F m)
    (hu : admits P (fun ω => F ω-c) H v a w X q)
    (h₁ : heightScale H v a w X 1 ≤ longScale H.δ X)
    (hl : losesMedian P F m q A (envelope H v a w X))
    (hc : ∀ x : ℝ, 0 < x → P.real {ω | x < |F ω-c|} ≤ (D*longScale H.δ X/x)^(4*q)) :
    ∃ (b : Bool) (z r : ℝ),
      let S := heightScale H v a w X r
      Relevant H v a w X r ∧ Source P F m q r S ∧
        rampLevel P F (envelope H v a w X) b m z q r A (Real.exp 8) S := by
  have hq' : 8 ≤ q := by linarith
  have hb := (scoreMoment hH hv hw ht hq' (r:=1) le_rfl hf hm hu).1
  have hL := zero_lt_one.trans_le (long_one hH.hδ ht)
  have h₂ := ceiling_law (m:=m) (by linarith : 0 < q) hD hL
    (hb.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))) hc
  obtain ⟨b,z,r,hr,h₃⟩ := levelOfFailure hH hv hw ht hq' hA ht' h₁ hl h₂
  exact ⟨b,z,r,hr,⟨hf,hm,H,v,a,w,X,c,hH,hv,hw,ht,hq',hr.2.2.1,rfl,hu⟩,h₃⟩

end TetrominoDeposition.Sh.Link.Median
