/- Le Chen. Splicing ordinary pieces and moving one end of a connection. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Offers
public import TetrominoDeposition.Exchange.MatchChoice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Vacancy (Trial)
open Shells.Variables (time_mono nearTime nearSite Visit)
open scoped NNReal

variable {s : Trial} {X : AxisZ} {a b c : Layer} {p q : History}
  {S : Scales} {v r L τ R w h D : ℝ}

open Shells.CuttingPlanarity
variable {opt : ZeroOption} {J : Bool} {m : ℤ} {x : ℝ}

variable {i j k l : ℤ} {K A δ η W B : ℝ}

lemma stitch (hp : p.Across X none a b) (hq : q.Across X none b c)
    (e : p.finish = q.start) : (p.join q).Across X none a c :=
  ⟨(join_across hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) e).1,hp.2.1,hq.2.2⟩

lemma finish_stitch (hp : p.Across X none a b) (hq : q.Across X none b c)
    (e : p.finish = q.start) : (p.join q).finish = q.finish :=
  join_right hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) e hq.1.2.2.1

lemma stitch_cost (hp : p.Across X none a b) (hq : q.Across X none b c) (v : ℝ) :
    Refill.cost v (p.join q) = Refill.cost v p + Refill.cost v q := by
  unfold Refill.cost History.duration
  rw [pay_join]
  change v * (time q.last - time p.first) - _ = _
  rw [hp.2.2,hq.2.1]
  ring

lemma section_of (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (h : a ≤ b) : Endpoints X none a b (p.site a) (p.site b) (p.restrict a b) :=
  ⟨restrict_across hp ha.1 hb.1 ⟨ha.2.1,h,hb.2.2⟩,rfl,
    site_piece hp.2.2.2.1 ⟨h,le_rfl⟩⟩

lemma pay_section (hp : p.Across X none a c) (b : Layer) :
    pay (p.restrict a b) + pay (p.restrict b c) = pay p := by
  rw [← pay_join,← hp.2.1,← hp.2.2,join_split hp.1]

lemma cost_section (hp : p.Across X none a c) (b : Layer) (v : ℝ) :
    Refill.cost v (p.restrict a b) + Refill.cost v (p.restrict b c) = Refill.cost v p := by
  unfold Refill.cost History.duration
  change v * (time b - time a) - _ + (v * (time c - time b) - _) = _
  rw [hp.2.1,hp.2.2,← pay_section hp b]
  ring

lemma bridge (hc : Connections X v r W B 8 K (1/16) A δ η) (hd : 0 ≤ δ*r)
    (hs : Variables.Separated none r W 8 K (1/16) a b i j)
    (hs' : Variables.Separated none r W 8 K (1/16) a b k l)
    (h₁ : |(i : ℝ)-k| ≤ δ*W) (h₂ : |(j : ℝ)-l| ≤ δ*W)
    (hp : Endpoints X none a b i j p) :
    ∃ q, Endpoints X none a b k l q ∧ Refill.cost v q ≤ Refill.cost v p + η*B := by
  obtain ⟨⟨u,hu,_⟩,hh⟩ := hc _ _ _ _ hs
  obtain ⟨y,hy,_⟩ := (hc _ _ _ _ hs').1
  have he := (abs_le.mp (hh _ _ _ _ hs' (by simpa using hd) (by simpa using hd) h₁ h₂ _ _ hu hy)).1
  have hm : u ≤ Refill.cost v p := hu.2 ⟨p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := hy.1
  exact ⟨q,hq,by linarith⟩

lemma move_start (hc : Connections X v r W B 8 K (1/16) A δ η)
    (hd : 0 ≤ δ*r) (hw : 0 ≤ δ*W) (hp : p.Across X none a c)
    (hb : p.On none b) (hs : Variables.Separated none r W 8 K (1/16) a b p.start (p.site b))
    (hn : nearSite (K*W) i) (he : |(p.start : ℝ)-i| ≤ δ*W) :
    ∃ q, q.Across X none a c ∧ q.start = i ∧ q.finish = p.finish ∧
      pay p ≤ pay q + η*B := by
  have ha : p.On none a := hp.2.1 ▸ (show p.On none p.first from
    ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩)
  have hc' : p.On none c := hp.2.2 ▸ (show p.On none p.last from
    ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩)
  have hl := section_of hp.1 ha hb (hp.2.1.symm.le.trans hb.2.1)
  have hr := section_of hp.1 hb hc' (hb.2.2.trans hp.2.2.le)
  rw [← hp.2.1,site_initial hp.1,hp.2.1] at hl
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₇⟩ := id hs
  obtain ⟨q,hq,hcost⟩ := bridge hc hd hs ⟨h₁,h₂,h₃,h₄,h₅,hn,h₇⟩ he
    (by simpa using hw) hl
  have eq := hq.2.2.trans hr.2.1.symm
  refine ⟨_,stitch hq.1 hr.1 eq,hq.2.1,finish_stitch hq.1 hr.1 eq |>.trans
    (hr.2.2.trans (congrArg p.site hp.2.2.symm)),?_⟩
  unfold Refill.cost at hcost
  rw [same_duration hq.1 hl.1] at hcost
  rw [pay_join,← pay_section hp b]
  linarith

end TetrominoDeposition.Sh.SquareMatch.Join
