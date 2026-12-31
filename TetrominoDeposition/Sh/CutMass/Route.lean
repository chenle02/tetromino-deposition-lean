/- Le Chen. B2–B4. Common routing and strict labels, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Witness
public import TetrominoDeposition.Sh.VacancyBounds.Witness

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

open Vacancy CuttingPlanarity

variable {d : Data} {m : Counts} {h : ℝ}

private lemma onPath {p : History} {c : Layer} (hp : path m (pre d.T) (post 0) p)
    (hc : Span (pre d.T) c) : p.On none c :=
  ⟨hc.2.1, by rw [hp.2.1,hp.2.2]; exact ⟨hc.2.2.1,hc.2.2.2⟩⟩

lemma route_meets (hm : good m) (hr : Route d m h) : meets m d.T d.A d.right := by
  let c := atLayer d (9*(d.T : ℝ)/20) false
  have hc : Span (pre d.T) c := (faces d _ _).1
  have hs : Span (pre d.T) (post 0) :=
    ⟨hc.1,(span_instant 0).2.1,hc.2.2.1.trans hc.2.2.2,le_rfl⟩
  obtain ⟨p,hp⟩ := (extremes m hm _ _ hs true d.A).1
  obtain ⟨q,hq⟩ := (extremes m hm _ _ hs true d.right).1
  obtain ⟨z,hz⟩ := hr
  exact ⟨p,q,⟨hp,hq⟩,c,onPath hp.1.1 hc,onPath hq.1.1 hc,
    ((hz d.A (by simp)).1 p hp).trans ((hz d.right (by simp)).1 q hq).symm⟩

/-- An optimal prefix cannot improve, so a reroute preserving the suffix
still attains both values and has the same full deficit. -/
private lemma preserve {c : Layer} {A : Sources} {p q : History} {i : ℤ}
    (hm : good m) (hc : Span (pre d.T) c) (hp : Through m d.T A c i h p)
    (hq : path m (pre d.T) (post 0) q) (hs : q.start = p.start)
    (he : q.site c = p.site c) (hle : pay (p.restrict (pre d.T) c) ≤ pay (q.restrict (pre d.T) c))
    (heq : q.restrict c (post 0) = p.restrict c (post 0)) :
    Through m d.T A c i h q := by
  obtain ⟨hp,hx,j,hj,ha,hv,hw⟩ := hp
  obtain ⟨hu,_,hf,hst,_⟩ := cut_path hq hc.2.1 ⟨hc.2.2.1,hc.2.2.2⟩
  have hmax := arrival_le (arrival_best hm A (pre d.T) c i)
    ⟨_,hu,⟨j,hst.trans (hs.trans hj),rfl⟩,hf.trans (he.trans hx)⟩
  rw [ha,WithBot.coe_le_coe] at hmax
  have hpay := le_antisymm hle (le_of_add_le_add_left hmax)
  refine ⟨hq,he.trans hx,j,hs.trans hj,by rw [← hpay,ha],by rw [heq,hv],?_⟩
  rw [pay_split hp (onPath hp hc),hpay] at hw
  rw [pay_split hq (onPath hq hc),heq]
  exact hw

lemma late_exclusion {o : Cut} {C₅ P₅ : ℝ} (hm : good m) (hr : Route d m h)
    (hw : d.WitnessEvent m C₅ P₅) (hH : 5*Real.log (2+d.n)^P₅ + 5 ≤ h)
    (ht : (d.T : ℝ)/2 ≤ o.1) (ho : d.contributes m o) : False := by
  let c := atLayer d (9*(d.T : ℝ)/20) false
  let a := atLayer d o.1 true
  obtain ⟨z,hz⟩ := hr
  obtain ⟨⟨l,r,hlr,hb⟩,p,q,hp,hq,_⟩ := (hw.2 o ho).1
  obtain ⟨b,hb'⟩ := exists_between hlr
  have he := hb b hb'
  unfold atAge at he
  rw [face_eq d ho.1.1] at hp hq he
  have hc : Span (pre d.T) c := (faces d _ _).1
  have ha : Span (pre d.T) a := (faces d _ _).1
  have hca : c ∈ Icc (pre d.T) a := by
    have ht' : 9*(d.T : ℝ)/20 ≤ o.1 := by linarith only [ht,show 0 ≤ (d.T : ℝ) from d.T.2]
    have hle := tsub_le_tsub_left (Real.toNNReal_mono ht') d.T
    exact ⟨hc.2.2.1,(span_pre hle).2.2.1.trans (pre_le_post _)⟩
  have changePath (A : Sources) (hA : A ∈ ({d.A,d.right} : Set Sources))
      (i : ℤ) (p : History) (hp : Through m d.T A a i (5*Real.log (2+d.n)^P₅ + 5) p) :
      ∃ q, Through m d.T A a i (5*Real.log (2+d.n)^P₅ + 5) q ∧
        (q.restrict (pre d.T) a).site c = z := by
    obtain ⟨q,hq,hs,he,hfull⟩ := (hz A hA).2 p (throughNear hp hH)
    obtain ⟨h₁,h₂,h₃⟩ := hfull o.1 ⟨ht,ho.1.2⟩ true
    exact ⟨q,preserve hm ha hp hq hs h₁ h₂ h₃,(site_piece hq.1.2.2.2.1 hca).trans he⟩
  obtain ⟨p',hp',ep⟩ := changePath d.A (by simp) _ p hp
  obtain ⟨q',hq',eq⟩ := changePath d.right (by simp) _ q hq
  exact Bounds.apart_prefixes hm ha.2.1 ⟨ha.2.2.1,ha.2.2.2⟩ he hp' hq' c
    ⟨⟨hc.2.1,hca⟩,⟨hc.2.1,hca⟩,ep.trans eq.symm⟩

end TetrominoDeposition.Sh.Cuts.Parts
