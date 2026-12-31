/-
Le Chen. T:sh-order, I11c. Carry A2 from one-sided clocks to any deterministic slab of the
pair. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Quarters
public import TetrominoDeposition.Sh.UprightAddition.Slide
public import TetrominoDeposition.Sh.UprightAddition.Sample
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Graphical PanelShift Trace.Meet

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {v a s : ℝ} {z i j : ℤ}

lemma from_between {X : AxisZ} {n : Counts} {p : History}
    (hm : ∀ t ≤ a+s, ∀ k, Launch X t k ↔ Launch (Anchor.axis n) (t + -(a+s)) k)
    (hp : Free.Between S a s z i j X p) :
    FreeSegment S 0 s z i j n (carry (-(a+s)) p) := by
  obtain ⟨hv,h₁,h₂,hx,hy⟩ := hp
  have hh := translate_segment (r := -(a+s)) (fun t _ ht => hm t ht) hv h₁ h₂
  have hl : before (-s) ≤ (carry (-(a+s)) p).first := by
    have he := (slide_le (r := -(a+s))).mpr h₁
    rw [slide_before,show a + -(a+s) = -s by ring] at he
    exact he
  have hr : (carry (-(a+s)) p).last ≤ after 0 := by
    have he := (slide_le (r := -(a+s))).mpr h₂
    rw [slide_after,add_neg_cancel] at he
    exact he
  refine ⟨⟨hh,rfl,rfl⟩,?_,hx,?_⟩
  · simp only [inside,Anchor.Span,Anchor.post,NNReal.coe_zero,neg_zero,zero_add]
    exact ⟨⟨hh.1,hh.2.1,hh.2.2.1,hr⟩,Prod.Lex.monotone_fst _ _ hl,
      Prod.Lex.monotone_fst _ _ hr⟩
  · rwa [finish_carry]

/-- A single translated count reader serves every pair of bins. The
identity on a closed slab is needed only almost surely on the sample. -/
lemma moment (hp : UprightPaths.{u}) (h : Clocks P N) (free : FreeTimes.{u} S v) :
    A3.Moment (model h) quarters S v := by
  obtain ⟨C,_,_,rate,c,s₁,hC,_,_,ha,_,hc,_,hZ⟩ := free
  refine ⟨rate,c,C,ha,hc,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [eventually_ge_atTop s₁] with s hs a z i j
  obtain ⟨M,hm,reg,loc,law,match₀⟩ := read_clock hp h (a+s)
  obtain ⟨Z,mZ,nn,hlocal,hmax,test⟩ := hZ s hs 0 z i j
  obtain ⟨_,hi,hb⟩ := test _ _ _ law
  have mp := (model h).pres
  have mf := mZ.comp hm
  refine ⟨Z ∘ M,mf,?_,fun _ => nn _,?_,(mp.integrable_comp mf.aestronglyMeasurable).mp hi,?_⟩
  · intro X Y hx hy he
    apply hlocal _ _ (reg _ hx) (reg _ hy)
    intro k t _ ht
    rw [loc X hx,loc Y hy]
    rw [NNReal.coe_zero,zero_add] at ht
    exact and_congr_right fun _ => he _ ⟨by linarith only [ht],
      by linarith only [t.coe_nonneg]⟩ (k,true) trivial
  · filter_upwards [match₀] with w hw p hseg
    have hq := from_between hw.2 hseg
    have hs' := (hmax _ hw.1).2 (.inr ⟨_,hq,rfl⟩)
    simp only [centred_carry] at hs'
    rw [score_eq]
    exact hs'
  · rw [← mp.map_eq,integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable]
    exact hb

end TetrominoDeposition.Sh.Upright.Addition
