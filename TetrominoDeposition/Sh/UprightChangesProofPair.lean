/-
Le Chen. T:sh-order, I14 W1. Two disjoint near-optimal paths of the two classes on one
axis. Before the cut they stay apart by a fixed fraction of the width, and at the cut the
costs of the two continuations differ by a small amount. Adapted from Sh/SquareMatch/OneRadius
(Costs, Penalty, Gap). Book, Chapter 20, E:sh-match-2.
-/
module

public import TetrominoDeposition.Sh.UprightChangesTarget
public import TetrominoDeposition.Sh.UprightRefillProofPay
public import TetrominoDeposition.Sh.UprightRefillProofVisits
public import TetrominoDeposition.Shells.Variables.PathCost
public import TetrominoDeposition.Shells.CuttingPlanarity.Reversal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Paired

open Shells Shells.CuttingPlanarity
open Shells.Variables (cut_cut)
open Cell (AxisZ)
open Refill.Box (pay_append time_le lt_time)

variable {X : AxisZ} {a b c : Layer} {p q u : History} {v : ℝ}

lemma stitch (hp : p.Across X none a b) (hq : q.Across X none b c)
    (e : p.finish = q.start) : (p.join q).Across X none a c :=
  ⟨(join_across hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) e).1,hp.2.1,hq.2.2⟩

lemma finish_stitch (hp : p.Across X none a b) (hq : q.Across X none b c)
    (e : p.finish = q.start) : (p.join q).finish = q.finish :=
  join_right hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) e hq.1.2.2.1

lemma stitch_cost (hp : p.Across X none a b) (hq : q.Across X none b c) (v : ℝ) :
    cost v (p.join q) = cost v p + cost v q := by
  unfold cost History.duration
  rw [pay_append]
  change v * (time q.last - time p.first) - _ = _
  rw [hp.2.2,hq.2.1]
  ring

lemma section_of (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (h : a ≤ b) : Endpoints X none a b (p.site a) (p.site b) (p.restrict a b) :=
  ⟨restrict_across hp ha.1 hb.1 ⟨ha.2.1,h,hb.2.2⟩,rfl,
    site_piece hp.2.2.2.1 ⟨h,le_rfl⟩⟩

lemma cost_section (hp : p.Across X none a c) (hb : p.On none b) (v : ℝ) :
    cost v p = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have h := Refill.ExteriorPrice.pay_cut (cutting X) hp.1 hb
  rw [hp.2.1,hp.2.2] at h
  unfold cost History.duration
  rw [h,hp.2.1,hp.2.2]
  simp only [History.restrict]
  ring

/-- The tail cost splits at a later layer. -/
lemma tail_split (hp : p.Across X none a c) {b d : Layer} (hb : p.On none b)
    (hd : p.On none d) (h : b ≤ d) (v : ℝ) :
    cost v (p.restrict b c) = cost v (p.restrict b d) + cost v (p.restrict d c) := by
  have hc : p.On none c := hp.2.2 ▸ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
  have hs' : (p.restrict b p.last).Across X none b c := by
    rw [hp.2.2]
    exact (section_of hp.1 hb hc (hb.2.2.trans_eq hp.2.2)).1
  have hdc : d ≤ c := hd.2.2.trans_eq hp.2.2
  rw [hp.2.2] at hs'
  have he := cost_section hs' (show (p.restrict b c).On none d from ⟨hd.1,h,hdc⟩) v
  rwa [cut_cut (cutting X) hp.1 hb hc le_rfl h hdc,
    cut_cut (cutting X) hp.1 hb hc h hdc le_rfl] at he

/-- The two classes at one cut. The true path passes 0 at the cut and the
false path 1. Each is within τB of the maximum of its class M. A path which
is within ξB and passes one of these two sites meets the path of its class
shortly before the cut. -/
structure Pair (X : AxisZ) (v r W B K τ ξ : ℝ) (f l : Layer)
    (offered : Bool → ℤ → ℝ → Prop) (M : Bool → ℝ) (q : Bool → History)
    (c : Bool → ℝ) : Prop where
  axis : RegularAxis X
  r_pos : 0 < r
  W_pos : 0 < W
  B_pos : 0 < B
  across : ∀ J, (q J).Across X none f l
  offer : ∀ J, offered J (q J).start (c J)
  best : ∀ J (p : History) x, p.Across X none f l → offered J p.start x → x + pay p ≤ M J
  slack : ∀ J, M J ≤ c J + pay (q J) + τ*B
  face : f ≤ before (-(8*r)) ∧ before (8*r) ≤ l
  cut : (q true).site (before 0) = 0 ∧ (q false).site (before 0) = 1
  apart : ∀ i J, i ≠ J → ∀ d ≤ before 0, ¬ (q J).MeetsAt (q i) none d
  range : ∀ J x, |x| ≤ 8*r → |((q J).site (before x) : ℝ)| ≤ K*W
  costs : ∀ J x y, |x| ≤ 8*r → |y| ≤ 8*r → x ≤ y →
    |cost v ((q J).restrict (before x) (before y))| ≤ K*B
  meet : ∀ i J (p : History) x, p.Across X none f l → offered J p.start x →
    M J - ξ*B ≤ x + pay p → p.site (before 0) = (q i).site (before 0) →
    ∃ d, p.MeetsAt (q J) none d ∧ time d ∈ Ioo (-(r/8)) 0

namespace Pair

variable {r W B K τ ξ x y z A δ η : ℝ} {f l : Layer} {offered : Bool → ℤ → ℝ → Prop}
  {M : Bool → ℝ} {w : Bool → History} {s : Bool → ℝ} {i J : Bool}

lemma before_le (h : x ≤ y) : before x ≤ before y :=
  Prod.Lex.toLex_mono ⟨h,le_rfl⟩

variable (O : Pair X v r W B K τ ξ f l offered M w s)
include O

lemma zero_near : |(0 : ℝ)| ≤ 8*r := by
  rw [abs_zero]
  linarith [O.r_pos]

lemma onBox (J : Bool) (hx : |x| ≤ 8*r) : (w J).On none (before x) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  refine ⟨pre_layer _ _,?_,?_⟩
  · rw [(O.across J).2.1]
    exact O.face.1.trans (before_le h₁)
  · rw [(O.across J).2.2]
    exact (before_le h₂).trans O.face.2

omit O in
/-- The excess of a path over the least cost of its class. -/
lemma excess (hp : p.Across X none f l) (J : Bool) (x : ℝ) :
    cost v p - x - (v * (time l - time f) - M J) = M J - (x + pay p) := by
  unfold cost History.duration
  rw [hp.2.1,hp.2.2]
  ring

lemma cost_bounds (J : Bool) :
    cost v (w J) - s J - (v * (time l - time f) - M J) ∈ Icc 0 (τ*B) := by
  rw [excess (O.across J)]
  exact ⟨sub_nonneg.mpr (O.best J _ _ (O.across J) (O.offer J)),by linarith [O.slack J]⟩

/-- A path of the class J which follows the other path up to the cut from
some time before -r/8 loses more than ξB. -/
lemma wrong (hp : p.Across X none f l) (ho : offered J p.start x) (hi : i ≠ J)
    (he : ∀ d, (w i).On none d → -(r/8) ≤ time d → d ≤ before 0 → p.site d = (w i).site d) :
    ξ*B < M J - (x + pay p) := by
  by_contra! hr
  obtain ⟨d,⟨_,hd,hs⟩,h₁,h₂⟩ := O.meet i J p x hp ho (by linarith)
    (he _ (O.onBox i O.zero_near) (by change -(r/8) ≤ (0:ℝ); linarith [O.r_pos]) le_rfl)
  have hd₀ : d ≤ before 0 := (lt_time (b := before 0) h₂).le
  have hr₀ := O.r_pos
  have hf : f ≤ d := O.face.1.trans
    (lt_time (a := before (-(8*r))) (show -(8*r) < time d by linarith)).le
  have hd' : (w i).On none d := ⟨hd.1,(O.across i).2.1.trans_le hf,
    hd₀.trans (O.onBox i O.zero_near).2.2⟩
  exact O.apart i J hi d hd₀ ⟨hd,hd',hs.symm.trans (he d hd' h₁.le hd₀)⟩

/-- Follow u to its end, the connection p, and then the path of i. -/
lemma conclude (hu : u.Across X none f a) (ho : offered J u.start x) (hy : |y| ≤ 8*r)
    (hp : Endpoints X none a (before y) u.finish ((w i).site (before y)) p)
    (hz : z ≤ 0 ∨ (i ≠ J ∧ y < -(r/8) ∧ z ≤ ξ)) :
    v * (time l - time f) - M J + z*B ≤
      cost v u - x + cost v p + cost v ((w i).restrict (before y) l) := by
  have hq := O.across i
  have hb := O.onBox i hy
  have hl : (w i).On none l := hq.2.2 ▸ ⟨hq.1.2.1,hq.1.2.2.1,le_rfl⟩
  have hs := section_of hq.1 hb hl (hb.2.2.trans_eq hq.2.2)
  have hm := stitch hu hp.1 hp.2.1.symm
  have ee := (finish_stitch hu hp.1 hp.2.1.symm).trans (hp.2.2.trans hs.2.1.symm)
  have hf := stitch hm hs.1 ee
  have hz' : z*B ≤ M J - (x + pay ((u.join p).join ((w i).restrict (before y) l))) := by
    rcases hz with hz|⟨hij,hy',hz⟩
    · exact (mul_nonpos_of_nonpos_of_nonneg hz O.B_pos.le).trans
        (sub_nonneg.mpr (O.best J _ _ hf ho))
    refine (mul_le_mul_of_nonneg_right hz O.B_pos.le).trans (O.wrong hf ho hij ?_).le
    intro d hd hd' _
    have hbd := (lt_time (a := before y) (hy'.trans_le hd')).le
    rw [join_right hm.1 hs.1.1 (hm.2.2.trans hs.1.2.1.symm) ee (hs.1.2.1.le.trans hbd)]
    exact site_piece hq.1.2.2.2.1 ⟨hbd,hd.2.2.trans_eq hq.2.2⟩
  rw [← excess (v := v) hf J x,stitch_cost hm hs.1,stitch_cost hu hp.1] at hz'
  linarith

/-- Where the two paths are close, their continuations have nearly the
same cost. Before the cut one of them would even save ξB. -/
lemma trade (hc : Swaps.Connections X none v r W B 8 K (1/16) A δ η) (hδ : 0 ≤ δ)
    (hx : |x| ≤ 8*r) (hy : |y| ≤ 8*r) (hxy : 1/16*r ≤ y - x)
    (hd : |((w i).site (before x) : ℝ) - (w J).site (before x)| ≤ δ*W)
    (hz : z ≤ 0 ∨ (i ≠ J ∧ y < -(r/8) ∧ z ≤ ξ)) :
    cost v ((w J).restrict (before x) l) + z*B ≤
      cost v ((w i).restrict (before x) l) + (η+τ)*B := by
  have hr := O.r_pos
  have hab : before x ≤ before y := before_le (by linarith)
  have hp := O.across J
  have ho := O.onBox J hx
  have hof : (w J).On none f := hp.2.1 ▸ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  have hu := section_of hp.1 hof ho (hp.2.1.symm.trans_le ho.2.1)
  have hst : ((w J).restrict f (before x)).start = (w J).start := by
    rw [hu.2.1,← hp.2.1,site_initial hp.1]
  have h₁ : Shells.Variables.Separated none r W 8 K (1/16) (before x) (before y)
      ((w i).site (before x)) ((w i).site (before y)) :=
    ⟨pre_layer _ _,pre_layer _ _,hx,hy,hxy,O.range i x hx,O.range i y hy⟩
  have h₂ : Shells.Variables.Separated none r W 8 K (1/16) (before x) (before y)
      ((w J).site (before x)) ((w i).site (before y)) :=
    ⟨pre_layer _ _,pre_layer _ _,hx,hy,hxy,O.range J x hx,O.range i y hy⟩
  obtain ⟨⟨m,hm,_⟩,hh⟩ := hc _ _ _ _ h₁
  obtain ⟨m',hm',_⟩ := (hc _ _ _ _ h₂).1
  have h₀ : (0:ℝ) ≤ δ*r := mul_nonneg hδ hr.le
  have he := (abs_le.mp (hh (.inl rfl) _ _ _ _ h₂ (.inl rfl) (by simpa using h₀)
    (by simpa using h₀) hd (by simpa using mul_nonneg hδ O.W_pos.le) _ _ hm hm')).1
  obtain ⟨p,hp',hpc,_⟩ := hm'
  obtain ⟨_,_,_,hmin⟩ := hm
  have hle := hmin _ (section_of (O.across i).1 (O.onBox i hx) (O.onBox i hy) hab)
  have hf := O.conclude (i := i) (z := z) hu.1 (by rw [hst]; exact O.offer J) hy
    (by rw [hu.2.2]; exact hp') hz
  have h₃ := (O.cost_bounds J).2
  rw [cost_section hp ho v] at h₃
  rw [tail_split (O.across i) (O.onBox i hx) (O.onBox i hy) hab]
  linarith

lemma at_cut (hc : Swaps.Connections X none v r W B 8 K (1/16) A δ η) (hδ : 0 ≤ δ)
    (hw : 1 ≤ δ*W) (i J : Bool) :
    cost v ((w J).restrict (before 0) l) ≤
      cost v ((w i).restrict (before 0) l) + (η+τ)*B := by
  have hr := O.r_pos
  have h := O.trade (i := i) (J := J) (x := 0) (y := r/2) (z := 0) hc hδ O.zero_near
    (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
    (by
      obtain ⟨h₁,h₂⟩ := O.cut
      cases i <;> cases J <;> simp only [h₁,h₂] <;> norm_num <;> linarith)
    (.inl le_rfl)
  linarith

lemma ordered (hx : |x| ≤ 8*r) (hn : x ≤ 0) :
    (w true).site (before x) < (w false).site (before x) := by
  by_contra! h
  have hle : before x ≤ before 0 := before_le hn
  have he (j : Bool) := section_of (O.across j).1 (O.onBox j hx) (O.onBox j O.zero_near) hle
  obtain ⟨d,h₁,_,hd⟩ := crossing O.axis (he false).1 (he true).1
    (by rw [(he false).2.1,(he true).2.1]; exact h)
    (by rw [(he false).2.2,(he true).2.2,O.cut.1,O.cut.2]; decide)
  have hm : d ∈ Icc (before x) (before 0) := h₁.2
  have ho (j : Bool) : (w j).On none d :=
    ⟨h₁.1,(O.onBox j hx).2.1.trans hm.1,hm.2.trans (O.onBox j O.zero_near).2.2⟩
  rw [site_piece (O.across false).1.2.2.2.1 hm,
    site_piece (O.across true).1.2.2.2.1 hm] at hd
  exact O.apart true false (by decide) d hm.2 ⟨ho false,ho true,hd⟩

/-- Away from the cut the two paths are separated on the scale W. -/
lemma gap (hc : Swaps.Connections X none v r W B 8 K (1/16) A δ η) (hδ : 0 ≤ δ)
    (hs : η+τ < ξ) (hx : -(3*r) ≤ x) (hx' : x ≤ -(r/2)) :
    δ*W < ((w false).site (before x) : ℝ) - (w true).site (before x) := by
  have hr := O.r_pos
  have h₀ : |x| ≤ 8*r := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : |-(r/4)| ≤ 8*r := abs_le.mpr ⟨by linarith,by linarith⟩
  have hn' : ((w true).site (before x) : ℝ) < (w false).site (before x) := by
    exact_mod_cast O.ordered h₀ (by linarith)
  by_contra! h
  have hd := (abs_of_pos (sub_pos.mpr hn')).le.trans h
  have hm := O.trade (i := false) (J := true) (y := -(r/4)) (z := ξ) hc hδ h₀ h₁
    (by linarith) hd (.inr ⟨by decide,by linarith,le_rfl⟩)
  rw [abs_sub_comm] at hd
  have hm' := O.trade (i := true) (J := false) (y := -(r/4)) (z := ξ) hc hδ h₀ h₁
    (by linarith) hd (.inr ⟨by decide,by linarith,le_rfl⟩)
  have hlt := mul_lt_mul_of_pos_right hs O.B_pos
  linarith

/-- Both continuations, from any time in the box, against the first one
from the cut. -/
lemma tail_near (hc : Swaps.Connections X none v r W B 8 K (1/16) A δ η) (hδ : 0 ≤ δ)
    (hw : 1 ≤ δ*W) (hs : η+τ ≤ 1) (J : Bool) (hx : |x| ≤ 8*r) :
    |cost v ((w J).restrict (before x) l) - cost v ((w true).restrict (before 0) l)| ≤
      (K+1)*B := by
  have h₁ := O.at_cut hc hδ hw J true
  have h₂ := O.at_cut hc hδ hw true J
  have hB := mul_le_mul_of_nonneg_right hs O.B_pos.le
  have hd : |cost v ((w J).restrict (before x) l) - cost v ((w J).restrict (before 0) l)| ≤
      K*B := by
    rcases le_total x 0 with h|h
    · rw [tail_split (O.across J) (O.onBox J hx) (O.onBox J O.zero_near) (before_le h),
        add_sub_cancel_right]
      exact O.costs J x 0 hx O.zero_near h
    · rw [abs_sub_comm,tail_split (O.across J) (O.onBox J O.zero_near) (O.onBox J hx)
        (before_le h),add_sub_cancel_right]
      exact O.costs J 0 x O.zero_near hx h
  rw [abs_le] at hd ⊢
  constructor <;> linarith

end Pair

end TetrominoDeposition.Sh.Upright.Matching.Paired
