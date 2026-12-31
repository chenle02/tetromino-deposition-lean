/-
Le Chen. L:mix-a52 with constants common to all fractions, unit C10 of plan (c). One frame
around a layer, and the panels on which a near maximizer meets the tests. Ported from
`Shells/Diameter` (the modules `Frame` and `Visit*`) with the units of space and of cost
apart. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Spread.Base
public import TetrominoDeposition.Shells.Diameter.Visit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Spread

open Cell (AxisZ)
open Shells Shells.Diameter
open Shells.Variables (Scales)

universe u

section

/-- The deterministic parameters at one cut. Bins and box centres
can use the same range of integer indices. -/
structure Frame where
  S : Spans
  v : ℝ
  a : ℝ
  T : ℝ
  s : ℝ
  c : Layer
  u : ℝ
  t : ℝ
  m : ℕ
  K : ℝ
  R : ℝ
  w : ℝ
  L : ℝ
  G : ℝ

namespace Frame

variable (F : Frame)

abbrev W := F.S.W F.t
abbrev b := F.S.B F.t
def boxes := grid F.G
def tests := trials F.m F.R F.W
def box (j : ℤ) : Region :=
  ⟨F.u,F.u+F.m*F.t,siteWindow (j*F.R) (3*F.R)⟩

def leads (f : Price) (floor : Option ℝ) (j : ℤ) :=
  Leads F.a F.T f (F.box j) floor F.b

def bridge (f : Price) (floor : Option ℝ) (j : ℤ) (i : ℕ × ℤ) :=
  Bridge F.a F.T f (F.box j) floor F.b (F.u+i.1*F.t) F.t
    (siteWindow (j*F.R+i.2*F.W) ((F.K+4)*F.W)) (F.v*F.t+(F.K+5)*F.b)

/-- The two possible reasons to compare scores at the cut. -/
def failure {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ) :=
  match floor with
  | some z => Hits F.a F.T (F.S.B F.s) l (r,z)
  | none => WideAt F.a F.T (F.S.B F.s) F.w F.c l r

def usable (X : AxisZ) : Prop :=
  ∀ p : ℕ → History, (∀ j < F.m, panel (F.u+j*F.t) F.t X (p j)) →
    (∀ j, j+1 < F.m → (p j).finish = (p (j+1)).start) →
    ⌊((p (F.m-1)).finish:ℝ)/F.W⌋ ∈ F.boxes →
    (∑ j ∈ Finset.range F.m, (p j).cost F.v) ≤ F.m*F.b →
    ∃ J : Finset ℕ, J ⊆ Finset.range F.m ∧ F.m ≤ 2*J.card ∧
      ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ F.K*F.W ∧ -(F.K*F.b) ≤ (p j).cost F.v

def controlled (f : Price) (X : AxisZ) : Prop :=
  ∀ p, Contender (slab F.a F.T X) f (F.S.B F.s) p →
    RangeCost F.S F.v F.s F.L p

structure Ready : Prop where
  s_pos : 0 < F.s
  t_ge : F.s ≤ F.t
  one : 1 ≤ F.m
  sB : 0 < F.S.B F.s
  W_pos : 0 < F.W
  wide : 2*F.W ≤ F.R
  small : 6*F.R ≤ F.w
  slack : 4*F.S.B F.s ≤ F.b
  range_le : F.L*F.S.W (F.m*F.t) ≤ F.R
  cost_le : F.L*F.S.B (F.m*F.t) ≤ F.m*F.b
  left : F.a ≤ F.u
  right : F.u+F.m*F.t ≤ F.a+F.T
  cut : F.c ∈ Icc (before F.u) (after (F.u+F.m*F.t))
  layer : IsLayer none F.c
  G_ge : 1 ≤ F.G

end Frame

end

section

namespace Frame

variable {F : Frame} {X : AxisZ} {p : History} {d : Layer}

lemma Ready.visits_span (hF : F.Ready) : F.s ≤ F.m*F.t := by
  have h : (1:ℝ) ≤ F.m := by exact_mod_cast hF.one
  linarith only [hF.t_ge,mul_le_mul_of_nonneg_right h (hF.s_pos.le.trans hF.t_ge)]

lemma Ready.visits_frame (hF : F.Ready) :
    before F.a ≤ before F.u ∧ before F.u ≤ before (F.u+F.m*F.t) ∧
      after (F.u+F.m*F.t) ≤ after (F.a+F.T) := by
  refine ⟨?_,?_,?_⟩
  · rcases hF.left.eq_or_lt with h|h
    · rw [h]
    · exact Prod.Lex.le_iff.mpr (.inl h)
  · have h := add_lt_add_right (hF.s_pos.trans_le hF.visits_span) F.u
    rw [add_zero] at h
    exact Prod.Lex.le_iff.mpr (.inl h)
  · rcases hF.right.eq_or_lt with h|h
    · rw [h]
    · exact Prod.Lex.le_iff.mpr (.inl h)

lemma visit_on (hF : F.Ready) (hp : slab F.a F.T X p)
    (hd : IsLayer none d) (hm : d ∈ Icc (before F.u) (after (F.u+F.m*F.t))) :
    p.On none d :=
  (slab_on hp).mpr ⟨hd,hF.visits_frame.1.trans hm.1,hm.2.trans hF.visits_frame.2.2⟩

lemma visit_within (hF : F.Ready) (hp : slab F.a F.T X p) :
    p.Within (before F.u) (before (F.u+F.m*F.t)) :=
  ⟨hp.2.1.trans_le hF.visits_frame.1,hF.visits_frame.2.1,
    ((splice_before_lt_after _).le.trans hF.visits_frame.2.2).trans_eq hp.2.2.symm⟩

lemma visit_radius (hF : F.Ready) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p) (hd : IsLayer none d)
    (hm : d ∈ Icc (before F.u) (after (F.u+F.m*F.t))) :
    |(p.site d:ℝ)-p.site F.c| ≤ F.R := by
  have h := hF.visits_frame.2.1.trans (splice_before_lt_after _).le
  have ha := visit_on hF hp (Or.inl rfl) ⟨le_rfl,h⟩
  have hb := visit_on hF hp (Or.inr (Or.inl rfl)) ⟨h,le_rfl⟩
  have hc := hr _ _ ha hb h
  change F.s ≤ F.u+F.m*F.t-F.u → _ at hc
  dsimp only [time,after,before,ofLex_toLex] at hc
  rw [add_sub_cancel_left] at hc
  exact ((hc hF.visits_span).2 d F.c (visit_on hF hp hd hm)
    (visit_on hF hp hF.layer hF.cut) hm hF.cut).trans hF.range_le

lemma visit_cost (hF : F.Ready) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p) :
    (p.restrict (before F.u) (before (F.u+F.m*F.t))).cost F.v ≤ F.m*F.b := by
  obtain ⟨hl,h,hu⟩ := visit_within hF hp
  have hc := hr (before F.u) (before (F.u+F.m*F.t)) ⟨.inl rfl,hl,h.trans hu⟩
    ⟨.inl rfl,hl.trans h,hu⟩ h
  dsimp only [time,before,ofLex_toLex] at hc
  rw [add_sub_cancel_left] at hc
  exact (le_abs_self _).trans ((hc hF.visits_span).1.trans hF.cost_le)

end Frame

end

section

namespace Frame

variable {F : Frame} {X : AxisZ} {p : History} {d : Layer}

lemma Ready.visit_pos (hF : F.Ready) : 0 < F.R := by
  linarith only [hF.W_pos,hF.wide]

lemma Ready.visit_gap (hF : F.Ready) : F.S.B F.s < F.b := by
  linarith only [hF.sB,hF.slack]

lemma visit_position (hF : F.Ready) (hX : Cutting X) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    (hd : IsLayer none d) (hm : d ∈ Icc (before F.u) (after (F.u+F.m*F.t))) :
    |(p.site d:ℝ)| ≤ (F.G-1)*F.W := by
  have ht : F.s ≤ F.T := by linarith only [hF.visits_span,hF.left,hF.right]
  have h : before F.a ≤ after (F.a+F.T) :=
    hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  have ha := (slab_on (c := before F.a) hp).mpr ⟨.inl rfl,le_rfl,h⟩
  have hb := (slab_on (c := after (F.a+F.T)) hp).mpr ⟨.inr (.inl rfl),h,le_rfl⟩
  have hc := hr _ _ ha hb h
  dsimp only [time,before,after,ofLex_toLex] at hc
  rw [add_sub_cancel_left] at hc
  have he := visit_on hF hp hd hm
  have hg := (hc ht).2 d _ he ha ((slab_on hp).mp he).2 ⟨le_rfl,h⟩
  rw [splice_start hX hp.1,hp.2.1] at hstart
  rw [abs_le] at hg ⊢
  constructor <;> linarith only [hg.1,hg.2,hstart,le_abs_self (p.site (before F.a):ℝ),
    neg_le_abs (p.site (before F.a):ℝ)]

lemma visit_center (hF : F.Ready) (hX : Cutting X) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W) :
    ∃ j ∈ F.boxes, |(p.site F.c:ℝ)-j*F.R| ≤ F.R := by
  have h := visit_position hF hX hp hr hstart hF.layer hF.cut
  have h' : F.W ≤ F.R := by linarith only [hF.W_pos,hF.wide]
  have he := h.trans (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hF.G_ge))
  exact ⟨_,grid_cover hF.visit_pos he⟩

lemma visit_bin (hF : F.Ready) (hX : Cutting X) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W) :
    ⌊((splicePanel p F.u F.t (F.m-1)).finish:ℝ)/F.W⌋ ∈ F.boxes := by
  have hm : F.m-1 < F.m := Nat.sub_lt hF.one one_pos
  rw [splicePanel_end hX hp.1 (hF.s_pos.le.trans hF.t_ge) (visit_within hF hp) hm]
  have h : before F.u ≤ spliceFace F.u F.t (F.m-1+1) ∧
      spliceFace F.u F.t (F.m-1+1) ≤ after (F.u+F.m*F.t) := by
    rw [Nat.sub_add_cancel hF.one]
    exact ⟨hF.visits_frame.2.1,(splice_before_lt_after _).le⟩
  exact (grid_cover hF.W_pos (visit_position hF hX hp hr hstart (.inl rfl) h)).1

end Frame

end

section

namespace Frame

variable {F : Frame} {X : AxisZ} {p : History} {j : ℤ} {i : ℕ}
  {f : Price} {floor : Option ℝ} {y s : ℝ}

lemma visit_panel_start (hF : F.Ready) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p) (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R)
    (hi : i < F.m) : |((splicePanel p F.u F.t i).start:ℝ)-j*F.R| ≤ 2*F.R := by
  have hm := spliceFace_mono F.u (hF.s_pos.le.trans hF.t_ge)
  have ha := hm (Nat.zero_le i)
  rw [spliceFace_zero] at ha
  have hb := (hm hi.le).trans (splice_before_lt_after _).le
  have he := visit_radius hF hp hr (d := spliceFace F.u F.t i) (.inl rfl) ⟨ha,hb⟩
  change |(p.site (spliceFace F.u F.t i):ℝ)-j*F.R| ≤ 2*F.R
  rw [abs_le] at he hj ⊢
  constructor <;> linarith

lemma visit_bridge (hF : F.Ready) (hX : Cutting X) (hp : Scores (slab F.a F.T X) f p y)
    (hr : RangeCost F.S F.v F.s F.L p) (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R)
    (hc : Clears F.a F.T f (F.box j) floor X s) (hy : s-y ≤ F.S.B F.s)
    (hi : i < F.m) (hd : |((splicePanel p F.u F.t i).displacement:ℝ)| ≤ F.K*F.W)
    (hk : -(F.K*F.b) ≤ (splicePanel p F.u F.t i).cost F.v) :
    ∃ k : ℤ, (i,k) ∈ F.tests ∧ F.bridge f floor j (i,k) X := by
  rw [History.displacement,Int.cast_sub] at hd
  obtain ⟨k,htest,hstart,hend⟩ := trials_cover hF.W_pos hF.wide hi
    (visit_panel_start hF hp.1 hr hj hi) hd
  obtain ⟨hp,r,hprice,rfl⟩ := hp
  have ht := hF.s_pos.le.trans hF.t_ge
  have hw := visit_within hF hp
  have hwi := splicePanel_within ht hw hi
  obtain ⟨hl,hls,hlf,hq,hqs,hqf⟩ := splice_outer hX hp (.inl rfl) (.inl rfl) hwi
  have he := splice_reward hX hp.1 (.inl rfl) (.inl rfl) hwi
  have hlast : before (F.u+i*F.t+F.t) = spliceFace F.u F.t (i+1) := by
    unfold spliceFace
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
  refine ⟨k,htest,_,p.restrict (spliceFace F.u F.t (i+1)) p.last,hl,?_,?_,?_,r,?_,hc.mono ?_⟩
  · change History.Across _ X none (before (F.u+i*F.t+F.t)) (after (F.a+F.T))
    rw [hlast]
    exact hq
  · rw [hlf]
    exact hstart
  · rw [hqs]
    rw [splicePanel_end hX hp.1 ht hw hi] at hend
    exact hend
  · rwa [hls,hqf]
  · have hpanel := (splice_panels hX hp.1 ht hw F.v).1 i hi
    rw [History.cost,panel_duration_gain hpanel] at hk
    unfold splicePanel at hk
    rw [he,Int.cast_add,Int.cast_add] at hy
    linarith only [hk,hy,hF.visit_gap,hF.sB]

end Frame

end

section

namespace Frame

variable {F : Frame} {X : AxisZ} {p : History} {j : ℤ} {f : Price}
  {floor : Option ℝ} {y s : ℝ}

lemma visit_many (hF : F.Ready) (hX : Cutting X) (hu : F.usable X)
    (hp : Scores (slab F.a F.T X) f p y) (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R) (hc : Clears F.a F.T f (F.box j) floor X s)
    (hy : s-y ≤ F.S.B F.s) :
    ∃ I : Finset (ℕ × ℤ), I ⊆ F.tests ∧ F.m ≤ 2*I.card ∧ ∀ i ∈ I, F.bridge f floor j i X := by
  classical
  obtain ⟨ha,hb,hs⟩ := splice_panels hX hp.1.1 (hF.s_pos.le.trans hF.t_ge)
    (visit_within hF hp.1) F.v
  obtain ⟨J,hJ,hsize,hgood⟩ := hu _ ha hb (visit_bin hF hX hp.1 hr hstart)
    (hs.trans_le (visit_cost hF hp.1 hr))
  let I := F.tests.filter (fun i => F.bridge f floor j i X)
  have hsub : J ⊆ I.image Prod.fst := by
    intro i hi
    obtain ⟨hd,hk⟩ := hgood i hi
    obtain ⟨k,ht,hb⟩ := visit_bridge hF hX hp hr hj hc hy (Finset.mem_range.mp (hJ hi)) hd hk
    exact Finset.mem_image.mpr ⟨(i,k),Finset.mem_filter.mpr ⟨ht,hb⟩,rfl⟩
  have hn := (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨I,Finset.filter_subset _ _,hsize.trans (Nat.mul_le_mul_left 2 hn),
    fun _ hi => (Finset.mem_filter.mp hi).2⟩

end Frame

end

section

namespace Frame

variable {F : Frame} {X : AxisZ} {n : ℕ} {l : Layout n} {r : Fin n → ℝ}
  {floor : Option ℝ} {j : ℤ}

lemma visit_avoids (hF : F.Ready) {p q : History} (hq : slab F.a F.T X q)
    (hr : RangeCost F.S F.v F.s F.L q) (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R)
    (hw : F.w < |(p.site F.c:ℝ)-q.site F.c|) : Avoids (F.box j) q := by
  intro d hd hm he
  change |(q.site d:ℝ)-j*F.R| ≤ 3*F.R at he
  have hg := visit_radius hF hq hr hd hm
  apply hw.not_ge
  rw [abs_le] at hj he hg ⊢
  constructor <;> linarith only [hj.1,hj.2,he.1,he.2,hg.1,hg.2,hF.small,hF.visit_pos]

lemma visit_witness (hF : F.Ready) (hc : F.controlled (l.price r) X)
    (he : F.failure l r floor X) :
    ∃ p y s, Maximum (slab F.a F.T X) (l.price r) ↑(s:ℝ) ∧
      Scores (slab F.a F.T X) (l.price r) p y ∧ s-y ≤ F.S.B F.s ∧
      ∀ j : ℤ, |(p.site F.c:ℝ)-j*F.R| ≤ F.R →
        ¬ F.leads (l.price r) floor j X ∧ Clears F.a F.T (l.price r) (F.box j) floor X s := by
  cases floor with
  | some z =>
    obtain ⟨s,hm,hz⟩ := he
    change s ∈ Icc z (z+F.S.B F.s) at hz
    obtain ⟨⟨p,hp⟩,hmax⟩ := maximum_iff.mp hm
    refine ⟨p,s,s,hm,hp,by rw [sub_self]; exact hF.sB.le,fun j _ => ⟨?_,?_,?_⟩⟩
    · rintro ⟨q,u,hq,hu⟩
      linarith only [hu.1 z rfl,hmax q u hq,hz.2,hF.visit_gap]
    · rintro _ h
      exact (Option.some.inj h) ▸ hz.1
    · exact fun q u hq _ => hmax q u hq
  | none =>
    obtain ⟨_,s,hm,p,y,hp,hy,q,w,hq,hw,hd⟩ := wide_at_iff.mp he
    have hr := hc q ((contender_at hm).mpr ⟨w,hq,hw⟩)
    have hmax := (maximum_iff.mp hm).2
    refine ⟨p,y,s,hm,hp,hy,fun j hj => ⟨?_,?_,?_⟩⟩
    · rintro ⟨k,u,hk,hu⟩
      have ha := visit_avoids hF hq.1 hr hj hd
      linarith only [hu.2 q w hq ha,hmax k u hk,hw,hF.visit_gap]
    · simp
    · exact fun k u hk _ => hmax k u hk

lemma fail_visits (hF : F.Ready) (hX : Cutting X) (hu : F.usable X)
    (hc : F.controlled (l.price r) X)
    (hstart : ∀ p y, Scores (slab F.a F.T X) (l.price r) p y →
      |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    (he : F.failure l r floor X) :
    ∃ j ∈ F.boxes, ¬ F.leads (l.price r) floor j X ∧ ∃ I : Finset (ℕ × ℤ),
      I ⊆ F.tests ∧ F.m ≤ 2*I.card ∧ ∀ i ∈ I, F.bridge (l.price r) floor j i X := by
  obtain ⟨p,y,s,hm,hp,hy,hj⟩ := visit_witness hF hc he
  have hr := hc p ((contender_at hm).mpr ⟨y,hp,hy⟩)
  obtain ⟨j,hbox,hnear⟩ := visit_center hF hX hp.1 hr (hstart p y hp)
  obtain ⟨hn,hclear⟩ := hj j hnear
  exact ⟨j,hbox,hn,visit_many hF hX hu hp hr (hstart p y hp) hnear hclear hy⟩

end Frame

end

section

namespace Frame

variable {F : Frame} {X : AxisZ} {n : ℕ} {l : Layout n} {r : Fin n → ℝ}

lemma visit_scores (hfin : FiniteSearch X) :
    {s | ∃ p, Scores (slab F.a F.T X) (l.price r) p s}.Finite := by
  have hstart : ∃ x : Fin n → ℤ, ∀ i u v, l.admits i u v → u = x i := by
    cases l with
    | free site => exact ⟨site,fun _ _ _ h => Eq.symm h⟩
    | pairs ends => exact ⟨fun i => (ends i).1,fun _ _ _ h => (congrArg Prod.fst h).symm⟩
  obtain ⟨x,hx⟩ := hstart
  have h := Set.finite_iUnion (fun i : Fin n =>
    (hfin none (before F.a) (after (F.a+F.T)) (x i)).image (fun p => r i + p.reward))
  apply h.subset
  rintro s ⟨p,hp⟩
  obtain ⟨hslab,i,hi,rfl⟩ := scores_iff.mp hp
  exact Set.mem_iUnion.mpr ⟨i,p,⟨hslab,hx i _ _ hi⟩,rfl⟩

lemma visit_attained (hfin : FiniteSearch X)
    (he : ∃ p s, Scores (slab F.a F.T X) (l.price r) p s) :
    Attained (slab F.a F.T X) (l.price r) := by
  obtain ⟨p,s,hp⟩ := he
  have hs := visit_scores (F := F) (l := l) (r := r) hfin
  obtain ⟨z,hz,hm⟩ := hs.toFinset.exists_max_image id ⟨s,hs.mem_toFinset.mpr ⟨p,hp⟩⟩
  exact ⟨z,maximum_iff.mpr ⟨hs.mem_toFinset.mp hz,
    fun q u hq => hm u (hs.mem_toFinset.mpr ⟨q,hq⟩)⟩⟩

lemma lead_visits (hF : F.Ready) (hfin : FiniteSearch X) (hc : F.controlled (l.price r) X)
    (floor : Option ℝ) :
    ∃ J : Finset ℤ, J.card ≤ 10 ∧ ∀ j ∈ F.boxes, F.leads (l.price r) floor j X → j ∈ J := by
  by_cases he : ∃ p s, Scores (slab F.a F.T X) (l.price r) p s
  · obtain ⟨s,hm⟩ := visit_attained he (hfin := hfin)
    obtain ⟨⟨p,hp⟩,hmax⟩ := maximum_iff.mp hm
    have hr := hc p ((contender_at hm).mpr ⟨s,hp,by rw [sub_self]; exact hF.sB.le⟩)
    refine ⟨_,grid_near F.boxes (p.site F.c:ℝ) hF.visit_pos,?_⟩
    rintro j hj ⟨q,u,hq,hu⟩
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    by_contra hn
    have ha : Avoids (F.box j) p := by
      intro d hd hm' hd'
      change |(p.site d:ℝ)-j*F.R| ≤ 3*F.R at hd'
      have h := visit_radius hF hp.1 hr hd hm'
      apply hn
      rw [abs_le] at hd' h ⊢
      constructor <;> linarith only [h.1,h.2,hd'.1,hd'.2]
    linarith only [hu.2 p s hp ha,hmax q u hq,hF.sB,hF.visit_gap]
  · refine ⟨∅,by simp,?_⟩
    rintro _ _ ⟨p,s,hp,_⟩
    exact (he ⟨p,s,hp⟩).elim

end Frame

end

end TetrominoDeposition.Mix.Spread
