/- Le Chen. I5, concatenation of gains, Chapter 20. Adapted from SQ1 Q6,
Sh/Tests/GainCut.lean and GainRestart.lean. -/
module

public import TetrominoDeposition.Sh.UprightRate.Parts
public import TetrominoDeposition.Sh.Tests.GainCut
public import TetrominoDeposition.Sh.UprightPathsProof
import TetrominoDeposition.Sh.AnchorProof
import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical BarTest
open Cell (Window initialWindow moveWindow)

universe u

open Shells
open Anchor (pre span_pre)

variable {n : Counts} {s t : Time} {i : ℤ} {p : History}

lemma free_max (hn : good n) (t : Time) (i : ℤ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre 0) p ∧ p.start = i ∧ pay p = v}
      (free n t i) := by
  have h := ((Upright.PathProof.agreement n hn).2 0 t bot_le i).2.2 0
  simp only [tilted,zero_mul,add_zero] at h
  exact h

/-- Any prefix can be continued with an optimum from its last site. -/
lemma pay_add_free_le (hn : good n) (hp : path n (pre t) (pre s) p) :
    pay p + free n s p.finish ≤ free n t p.start := by
  obtain ⟨q,hq,hx,hv⟩ := (free_max hn s p.finish).1
  have hj := (AnchorTest.concatenate hp hq hx.symm).1
  exact (free_max hn t p.start).2 ⟨p.join q,hj,rfl,by rw [Upright.PathProof.pay_join,hv]⟩

/-- Every decision pays at least 3/4, and a path can stay at all rings of its site. -/
lemma stay_score (hn : good n) (t : Time) (i : ℤ) :
    (3/4 : ℝ) * n i t ≤ free n t i := by
  have ha (j : ℕ) (hj : j < n i t) : arrival n i t j ∈ Ioc 0 t :=
    ⟨(arrival_spec hn.1 hj).1.1,arrival_horizon _ _ _ _⟩
  obtain ⟨cs,q,hq,hpos⟩ := Cell.anchor_count_route hn.1
    (flow_answer reads_raise hn (Cell.marks full) 0 0 t i) le_rfl ha
  have hlen := hpos.trans (Cell.cell_size hq).2.2
  obtain ⟨p,hp,hi,_,hw,_⟩ := (Upright.PathProof.moves_iff hn bot_le).mp
    (show moves (3/4) n full 0 i (Ioc 0 t) cs i (reward (3/4) cs) from ⟨⟨q,hq⟩,rfl⟩)
  have hs : p.steps.length = cs.length := by
    rw [← hw,History.word,List.length_map]
  have hb := (((Upright.PathProof.geometry.2 n hn).2 _ _ (span_pre bot_le)).2.2 p hp).2.1
  have hc : (n i t : ℝ) ≤ p.steps.length := by
    rw [hs]
    exact_mod_cast hlen
  exact ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans hb).trans
    ((free_max hn t i).2 ⟨p,hp,hi,rfl⟩)

lemma picked_cut (hn : good n) (hd : Cell.exactDepth n) (hst : s ≤ t)
    (F : AnchorField → ℤ)
    (hf : ∀ X : AnchorField, (∃ i, (X 0 ⟨(s,t),hst⟩).1 i = (X 0 ⟨(s,t),hst⟩).2 .output 0) →
      (X 0 ⟨(s,t),hst⟩).1 (F X) = (X 0 ⟨(s,t),hst⟩).2 .output 0) :
    score (3/4) n full 0 ⟨(s,t),hst⟩ .output 0 + free n s (F (anchorField (3/4) n)) ≤
      free n t 0 := by
  let w : Window := ⟨(s,t),hst⟩
  let X := anchorField (3/4) n
  have hmax := (scoreMaxima (3/4) ⟨by norm_num,by norm_num⟩ n hn full 0 w 0).2 hd .output
  obtain ⟨i,a,ha,he⟩ := hmax.1.1
  simp only [Cell.EndFixed.start,Cell.EndFixed.finish,zero_mul,add_zero] at ha he
  have hp := hf X ⟨i,by
    change (best (3/4) n full s t (0+i) 0).unbotD (-1) = score (3/4) n full 0 w .output 0
    rw [ha,WithBot.unbotD_coe,he]⟩
  change (best (3/4) n full s t (0+F X) 0).unbotD (-1) = score (3/4) n full 0 w .output 0 at hp
  rw [zero_add] at hp
  have hb : best (3/4) n full s t (F X) 0 = ↑(score (3/4) n full 0 w .output 0) := by
    cases hy : best (3/4) n full s t (F X) 0 with
    | bot =>
      rw [hy,WithBot.unbotD_bot] at hp
      linarith [hmax.2.1]
    | coe a =>
      rw [hy,WithBot.unbotD_coe] at hp
      rw [hp]
  obtain ⟨cs,hcs⟩ := ((best_coe hn hst).mp hb).1
  obtain ⟨p,hh,h0,hx,_,hv⟩ := (Upright.PathProof.moves_iff hn hst).mp hcs
  have h := pay_add_free_le hn hh
  rw [hv,hx,h0] at h
  exact h

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Project the later score and its chosen input from the future field,
and the entire earlier flat profile from the past. -/
lemma gain_cat (hn : Clocks P N) (s t : Time) (a b : ℝ) :
    P {ω | a ≤ free (N ω) s 0} * P {ω | b ≤ free (N ω) t 0} ≤
      P {ω | a + b ≤ free (N ω) (s+t) 0} := by
  let X := fun ω => anchorField (3/4) (N ω)
  let W := initialWindow t
  obtain ⟨f,hf,H⟩ := AnchorTest.choose_input W
  let later := fun (x : Counts × AnchorField) => ((x.2 0 W).2 .output 0, f x.2)
  have ml : Measurable later :=
    (show Measurable (fun x : Counts × AnchorField => (x.2 0 W).2 .output 0) by
      fun_prop).prodMk (hf.comp measurable_snd)
  let earlier := fun (x : Counts × (ℤ → {w : Window // w.val.2 ≤ s} →
      (ℤ → ℝ) × (Cell.EndFixed → ℝ → ℝ))) (i : ℤ) =>
        (x.2 i ⟨initialWindow s,le_rfl⟩).2 .output 0
  have me : Measurable earlier := by fun_prop
  obtain ⟨hi,hd⟩ := (Anchor.anchorRestart (3/4) ⟨by norm_num,by norm_num⟩ Ω P N hn).1 s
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
    have hh := (Anchor.anchorLaws (3/4) ⟨by norm_num,by norm_num⟩ Ω P N hn).1 i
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
  filter_upwards [Anchor.anchorReader.2 Ω P N hn] with ω hω hab
  let F := fun x : AnchorField => f (fun i w => x i (moveWindow s w))
  have hx (x : AnchorField) := H (fun i w => x i (moveWindow s w))
  have hh := picked_cut (s := s) (t := s+t) hω.1 hω.2 le_self_add F (fun x => by
    simpa only [W,initialWindow,moveWindow,add_zero,F] using hx x)
  have hl' : b ≤ score (3/4) (N ω) full 0 ⟨(s,s+t),le_self_add⟩ .output 0 := by
    have e : b ≤ (X ω 0 (moveWindow s W)).2 .output 0 := hab.1
    simpa only [W,initialWindow,moveWindow,add_zero,X,anchorField] using e
  exact (add_comm a b).le.trans ((add_le_add hl' hab.2).trans hh)

/-- The Q0 reader identifies the law on different clock spaces. -/
lemma score_law (hn : Clocks P N)
    {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {M : Ω' → Counts} (hm : Clocks Q M) (t : Time) :
    IdentDistrib (fun ω => free (N ω) t 0) (fun ω => free (M ω) t 0) P Q := by
  have hc : IdentDistrib N M P Q := Cell.independent_family hn.2.2.1 hm.2.2.1
    (fun _ => hn.1.eval) (fun _ => hm.1.eval) fun i => Cell.site_law hn hm i i
  obtain ⟨read,mr,hr⟩ := Anchor.anchorReader.{u}.1 (3/4) ⟨by norm_num,by norm_num⟩
  let g := fun n : Counts => (read (initialWindow t,n) 0).2 .output 0
  have mg : Measurable g := by unfold g; fun_prop
  have hgm := hc.comp mg
  refine (IdentDistrib.of_ae_eq hgm.aemeasurable_fst ?_).symm.trans
    (hgm.trans (IdentDistrib.of_ae_eq hgm.aemeasurable_snd ?_))
  · filter_upwards [Anchor.anchorReader.2 Ω P N hn] with ω hω
    simp only [Function.comp_def,g,hr _ hω.1 hω.2]
    rfl
  · filter_upwards [Anchor.anchorReader.2 Ω' Q M hm] with ω hω
    simp only [Function.comp_def,g,hr _ hω.1 hω.2]
    rfl

end TetrominoDeposition.Sh.Upright.Gain
