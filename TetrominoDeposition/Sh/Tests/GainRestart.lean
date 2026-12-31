/-
Le Chen. Chapter 20. Independent concatenation at a random spatial site, using the
restart and shift laws of Q0.
-/
module

public import TetrominoDeposition.Sh.Tests.GainCut
import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Project the later score and its chosen input from the future field,
and the entire earlier flat profile from the past. -/
lemma gain_cat (h : AnchorLayer.{u}) (hn : Clocks P N) (s t : Time) (a b : ℝ) :
    P {ω | a ≤ free (N ω) s 0} * P {ω | b ≤ free (N ω) t 0} ≤
      P {ω | a + b ≤ free (N ω) (s+t) 0} := by
  let X := fun ω => anchorField 1 (N ω)
  let W := initialWindow t
  obtain ⟨f,hf,H⟩ := choose_input W
  let later := fun (x : Counts × AnchorField) => ((x.2 0 W).2 .output 0, f x.2)
  have ml : Measurable later :=
    (show Measurable (fun x : Counts × AnchorField => (x.2 0 W).2 .output 0) by
      fun_prop).prodMk (hf.comp measurable_snd)
  let earlier := fun (x : Counts × (ℤ → {w : Window // w.val.2 ≤ s} →
      (ℤ → ℝ) × (Cell.EndFixed → ℝ → ℝ))) (i : ℤ) =>
        (x.2 i ⟨initialWindow s,le_rfl⟩).2 .output 0
  have me : Measurable earlier := by fun_prop
  obtain ⟨hi,hd⟩ := (h.2.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hn).1 s
  let Y := fun ω i => free (N ω) s i
  let L := fun ω => ((X ω 0 (moveWindow s W)).2 .output 0,
    f (fun i w => X ω i (moveWindow s w)))
  have hi' : IndepFun L Y P := hi.symm.comp ml me
  have mL : AEMeasurable L P := ml.comp_aemeasurable hd.aemeasurable_fst
  have mY : AEMeasurable Y P :=
    (show Measurable (fun x : Counts × AnchorField => fun i : ℤ =>
      (x.2 i (initialWindow s)).2 .output 0) by fun_prop).comp_aemeasurable hd.aemeasurable_snd
  let G := fun i : ℤ => {x : ℤ → ℝ | a ≤ x i}
  have mG : ∀ i, MeasurableSet (G i) := fun i =>
    measurableSet_le measurable_const (measurable_pi_apply i)
  have he (i) : P (Y ⁻¹' G i) = P {ω | a ≤ free (N ω) s 0} := by
    have hh := (h.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hn).1 i
    let g := fun x : AnchorField => (x 0 (initialWindow s)).2 .output 0
    have mg : Measurable g := by fun_prop
    have eq := (hh.comp mg).measure_mem_eq (measurableSet_Ici (a := a))
    simp only [Function.comp_def,g,shift,zero_add] at eq
    exact eq
  have hl : P {ω | (L ω).1 ∈ Ici b} = P {ω | b ≤ free (N ω) t 0} :=
    (hd.comp ml.fst).measure_mem_eq measurableSet_Ici
  have key := Cell.Rate.pick_prob mL mY hi' (measurableSet_Ici (a := b)) mG he
  rw [mul_comm, ← hl, ← key]
  refine measure_mono_ae ?_
  filter_upwards [h.1.2 Ω P N hn] with ω hω hab
  let F := fun x : AnchorField => f (fun i w => x i (moveWindow s w))
  have hx (x : AnchorField) := H (fun i w => x i (moveWindow s w))
  have hh := picked_cut (s := s) (t := s+t) hω.1 hω.2 le_self_add F (fun x => by
    simpa only [W,initialWindow,moveWindow,add_zero,F] using hx x)
  have hl' : b ≤ score 1 (N ω) full 0 ⟨(s,s+t),le_self_add⟩ .output 0 := by
    have e : b ≤ (X ω 0 (moveWindow s W)).2 .output 0 := hab.1
    simpa only [W,initialWindow,moveWindow,add_zero,X,anchorField] using e
  exact (add_comm a b).le.trans ((add_le_add hl' hab.2).trans hh)

/-- The Q0 reader identifies the law on different clock spaces. -/
lemma score_law (h : AnchorReader.{u}) (hn : Clocks P N)
    {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {M : Ω' → Counts} (hm : Clocks Q M) (t : Time) :
    IdentDistrib (fun ω => free (N ω) t 0) (fun ω => free (M ω) t 0) P Q := by
  have hc : IdentDistrib N M P Q := Cell.independent_family hn.2.2.1 hm.2.2.1
    (fun _ => hn.1.eval) (fun _ => hm.1.eval) fun i => Cell.site_law hn hm i i
  obtain ⟨read,mr,hr⟩ := h.1 1 ⟨zero_lt_one,le_rfl⟩
  let g := fun n : Counts => (read (initialWindow t,n) 0).2 .output 0
  have mg : Measurable g := by unfold g; fun_prop
  have hgm := hc.comp mg
  refine (IdentDistrib.of_ae_eq hgm.aemeasurable_fst ?_).symm.trans
    (hgm.trans (IdentDistrib.of_ae_eq hgm.aemeasurable_snd ?_))
  · filter_upwards [h.2 Ω P N hn] with ω hω
    simp only [Function.comp_def,g,hr _ hω.1 hω.2]
    rfl
  · filter_upwards [h.2 Ω' Q M hm] with ω hω
    simp only [Function.comp_def,g,hr _ hω.1 hω.2]
    rfl

end TetrominoDeposition.Sh.AnchorTest
