/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. The two new maxima share a segment with
controlled gain. Adapted from Shells.Count.{LateCore,Bridge,Join,Rise}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofExcursion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Room entrance exitLayer window_start window_stop)
open Shells.Count (Visit whole_on)

section

open Diameter (splice_restrict)

def Rising (v N r B W C : ℝ) (z : Centre) (X Y : AxisZ) (f : Rewards)
    (h : ℝ) (j : Bool) : Prop :=
  ∃ (p : History) (m n : ℝ), Original v N r B W C z X f j m p ∧
    IsGreatest (Scores N Y f j) n ∧ h-4*(C*B) ≤ n-m

variable {X Y : AxisZ} {v N r B W C b L h m : ℝ} {z : Centre}
  {p q : History} {f : Rewards} {j : Bool}

lemma Original.confined (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z) (hq : Core z b W Y q)
    (hv : 0 ≤ centred v q) :
    q.Confined none (siteWindow z.2 (3*W)) := by
  have hl : 0 < L := by linarith only [g.unit,g.height,g.upper]
  have hc : 4*(C*B) ≤ L := by linarith only [g.unit,g.height,g.upper]
  exact exc_confined g.cutOld g.cutNew g.mono g.extra g.width hl hc g.required
    (o.old_segment g.cutOld hr g.span) q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 hv

lemma Rising.segment (s : Rising v N r B W C z X Y f h j)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hq : Near N Y f j (8*(C*B)) q) :
    Visit r W z q ∧ q.Valid Y none ∧ ∃ a c,
      Common.Segment z.1 b z.2 (3*W) Y (q.restrict a c) ∧
        h-(100*C)*B ≤ centred v (q.restrict a c) := by
  obtain ⟨p,m,n,o,hn,hd⟩ := s
  have hu : 8*(C*B) < n-m := by linarith only [g.height,g.unit,hd]
  obtain ⟨a,c,ha,_,hw,hk,hk'⟩ := o.outer_bound g hr hn hq hu
  have hvalid := (charge_of_contender hn hq v).1.1
  have hscore : h-(100*C)*B ≤ centred v (q.restrict a c) := by
    linarith only [hd,hk',g.unit]
  have hv : 0 ≤ centred v (q.restrict a c) := by
    linarith only [hscore,g.height,g.unit]
  refine ⟨?_,hvalid,a,c,⟨hk.1,hk.2.1,hk.2.2.1,o.confined g hr hk hv⟩,hscore⟩
  have ht : time a ∈ Icc z.1 (z.1+b) :=
    ⟨Interior.time_mono hk.2.1,(Interior.time_mono hw.2.1).trans
      (Interior.time_mono hk.2.2.1)⟩
  exact ⟨a,⟨ha,hw.1,hw.2.1.trans hw.2.2⟩,g.place hr.pos ht hk.2.2.2.1⟩

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma Original.bridge (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hq : Core z b W Y q) (hv : 0 ≤ centred v q) :
    ∃ w, Ride v Y (entrance r z) (exitLayer r z) (p.site (entrance r z))
      (p.site (exitLayer r z)) (-(C*B) + centred v q + -(C*B)) w ∧
      w.Confined none (siteWindow z.2 (C*W)) := by
  obtain ⟨hvalid,ha,hc,hi,hk⟩ := hq
  have ht := Interior.time_mono hvalid.2.2.1
  have hl : z.1 ≤ time q.first := Interior.time_mono ha
  have hu : time q.last ≤ z.1+b := Interior.time_mono hc
  obtain ⟨_,hd,hd'⟩ := link_ride (o.mid.2 _ hvalid.1 _
    (g.place hr.pos ⟨hl,ht.trans hu⟩ hi)).1 g.replay
  obtain ⟨_,he,he'⟩ := link_ride (o.mid.2 _ hvalid.2.1 _
    (g.place hr.pos ⟨hl.trans ht,hu⟩ hk)).2 g.replay
  have hh : Ride v Y q.first q.last q.start q.finish (centred v q) q :=
    ⟨⟨hvalid,rfl,rfl⟩,rfl,rfl,le_rfl⟩
  have hh' : q.Confined none (siteWindow z.2 (C*W)) := by
    intro d h
    have h' : |(q.site d:ℝ)-z.2| ≤ 3*W := o.confined g hr ⟨hvalid,ha,hc,hi,hk⟩ hv _ h
    exact h'.trans (mul_le_mul_of_nonneg_right (by linarith [g.large]) (by linarith [g.width]))
  exact ⟨_,(hd.join hh g.cutNew).join he g.cutNew,
    (hd.join hh g.cutNew).confine he g.cutNew (hd.confine hh g.cutNew hd' hh') he'⟩

/-- All positions outside the new middle are the original ones. -/
def Keeps (r : ℝ) (z : Centre) (p w : History) :=
  ∀ d, w.On none d → d ≤ entrance r z ∨ exitLayer r z ≤ d → w.site d = p.site d

lemma Keeps.prefix (hu : Keeps r z p w) (hp : whole N X p) (hw : whole N Y w)
    (hd : w.On none a) (ha : a ≤ entrance r z) :
    p.On none a ∧ w.site a = p.site a :=
  ⟨(whole_on hp).mpr ((whole_on hw).mp hd),hu a hd (.inl ha)⟩

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma Original.join_core (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hq : Core z b W Y q) (hv : 0 ≤ centred v q) :
    ∃ (w : History) (s t d : ℝ), (f j).1 p.start = ↑s ∧ (f j).2 p.finish = ↑t ∧
      Ride v Y (before 0) (after N) p.start p.finish d w ∧
      m + centred v q - 4*(C*B) ≤ s+t+d+v*N ∧
      Keeps r z p w ∧ Narrow r W C z w := by
  let a := entrance r z
  let c := exitLayer r z
  obtain ⟨e,he,he'⟩ := o.bridge g hr hq hv
  obtain ⟨hl,hu,s,t,hi,hk,hd⟩ := o.outer g.cutOld hr
  obtain ⟨l,hl',hl''⟩ := hl.raise g.replay
  obtain ⟨u,hu',hu''⟩ := hu.raise g.replay
  let w := (l.join e).join u
  have hlm := hl'.join he g.cutNew
  have htotal := hlm.join hu' g.cutNew
  have hw : whole N Y w := htotal.path
  have hv' := hr.inside o.path
  obtain ⟨h₁,h₂⟩ := hl'.sites he g.cutNew
  obtain ⟨h₃,h₄⟩ := hlm.sites hu' g.cutNew
  have hs : Keeps r z p w := by
    intro d h
    have ht : d ∈ Icc (before 0) (after N) :=
      ⟨hw.2.1.symm.trans_le h.2.1,h.2.2.trans_eq hw.2.2⟩
    rintro (h'|h')
    · have hmem : d ∈ Icc (before 0) a := ⟨ht.1,h'⟩
      exact (h₃ _ ⟨ht.1,h'.trans hv'.2.1⟩).trans ((h₁ _ hmem).trans
        ((hl'' d h.1 hmem).trans ((g.cutOld.1 _ _ o.path.1 _ _ o.path.1.1
          (show IsLayer none a from .inl rfl) ⟨le_rfl,hv'.1,hv'.2.1.trans hv'.2.2⟩).2
            d ⟨o.path.2.1.trans_le ht.1,h'⟩)))
    · have hmem : d ∈ Icc c (after N) := ⟨h',ht.2⟩
      exact (h₄ _ hmem).trans ((hu'' d h.1 hmem).trans
        ((g.cutOld.1 _ _ o.path.1 c _ (.inr (.inl rfl)) o.path.1.2.1
          ⟨hv'.1.trans hv'.2.1,hv'.2.2,le_rfl⟩).2 d ⟨h',ht.2.trans_eq o.path.2.2.symm⟩))
  refine ⟨w,s,t,_,hi,hk,htotal,by linarith only [hd],hs,?_⟩
  intro d h ht
  by_cases hf : d ≤ a ∨ c ≤ d
  · rw [hs d h hf]
    exact o.band d ((whole_on o.path).mpr ((whole_on hw).mp h)) ht
  push Not at hf
  have hm : d ∈ Icc a c := ⟨hf.1.le,hf.2.le⟩
  have hd' : before 0 ≤ d := hw.2.1.symm.trans_le h.2.1
  have heq : w.site d = e.site d := (h₃ _ ⟨hd',hm.2⟩).trans (h₂ _ hm)
  rw [heq]
  exact he' d ⟨h.1,he.path.2.1.trans_le hm.1,hm.2.trans_eq he.path.2.2.symm⟩

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma Original.rise (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : IsGreatest (Scores N Y f j) n) : h-4*(C*B) ≤ n-m := by
  obtain ⟨q,⟨hq,ha,hc,hs⟩,hv⟩ := g.required.1
  have hi := hs _ (show q.On none q.first from ⟨hq.1,le_rfl,hq.2.2.1⟩)
  have hk := hs _ (show q.On none q.last from ⟨hq.2.1,hq.2.2.1,le_rfl⟩)
  rw [← splice_start g.cutNew hq] at hi
  have hu : 0 ≤ centred v q := by linarith only [hv,g.unit,g.height]
  obtain ⟨_,_,_,_,hi',hk',hw,hd,_⟩ := o.join_core g hr ⟨hq,ha,hc,hi,hk⟩ hu
  linarith only [hd,hv,charge_upper hn hi' hk' hw]

lemma Original.extract (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : IsGreatest (Scores N Y f j) n) :
    ∃ q, Core z b W Y q ∧ 0 ≤ centred v q ∧ n-m-4*(C*B) ≤ centred v q ∧
      centred v q ≤ L := by
  obtain ⟨w,hw⟩ := (top_iff.mp hn).1
  have ht : Near N Y f j 0 w :=
    (near_iff hn).mpr ⟨n,hw,(sub_self _).le⟩
  have hd := o.rise g hr hn
  have hs : 0 < n-m := by linarith only [hd,g.height,g.unit]
  obtain ⟨a,c,_,_,_,hq,hv⟩ := o.outer_bound g hr hn ht hs
  rw [sub_zero] at hv
  have hv' : 0 ≤ centred v (w.restrict a c) := by linarith only [hd,g.height,g.unit,hv]
  exact ⟨_,hq,hv',hv,g.required.2.1 _ ⟨hq.1,hq.2.1,hq.2.2.1,o.confined g hr hq hv'⟩⟩

/-- No maximization over arbitrary inner cuts is needed. A winner
from the larger of the two rises already gives enough gain for both. -/
lemma common_segment {d e : Bool → ℝ} {p : Bool → History}
    (o : ∀ j, Original v N r B W C z X f j (d j) (p j))
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : ∀ j, IsGreatest (Scores N Y f j) (e j)) :
    ∃ q, Core z b W Y q ∧ 0 ≤ centred v q ∧ centred v q ≤ L ∧
      ∀ j, e j - d j - 4*(C*B) ≤ centred v q := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => e i - d i)
    Finset.univ_nonempty
  obtain ⟨q,hq,hv,hd,hl⟩ := (o j).extract g hr (hn j)
  exact ⟨q,hq,hv,hl,fun i => le_trans (sub_le_sub (hj i (Finset.mem_univ i)) le_rfl) hd⟩

end

end TetrominoDeposition.Sh.Upright.Counting
