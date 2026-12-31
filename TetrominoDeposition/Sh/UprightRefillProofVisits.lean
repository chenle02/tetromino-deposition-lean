/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Visits (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillTarget
public import TetrominoDeposition.Sh.Anchor.Finite
public import TetrominoDeposition.Shells.CuttingPlanarity.Single

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {m : Counts} {p : History} {a b c : Layer}

lemma time_le (h : a ≤ b) : time a ≤ time b := Prod.Lex.monotone_fst _ _ h

lemma lt_time (h : time a < time b) : a < b :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

lemma faces (hc : IsLayer none c) : before (time c) ≤ c ∧ c ≤ after (time c) := by
  rcases hc with h|h|⟨h,_⟩
  · exact ⟨h.symm.le,h.le.trans (pre_lt_post _).le⟩
  · exact ⟨(pre_lt_post _).le.trans h.symm.le,h.le⟩
  · exact (h rfl).elim

lemma low {t : ℝ} (hc : IsLayer none c) (ht : t ≤ time c) : before t ≤ c := by
  rcases ht.eq_or_lt with rfl|h
  · exact (faces hc).1
  · exact (lt_time (a := before t) h).le

lemma high {t : ℝ} (hc : IsLayer none c) (ht : time c ≤ t) : c ≤ after t := by
  rcases ht.eq_or_lt with rfl|h
  · exact (faces hc).2
  · exact (lt_time h).le

lemma edge (hc : IsLayer none c) {t : ℝ} (h : c < after t) : c ≤ before t := by
  have ht : time c ≤ t := time_le h.le
  rcases ht.eq_or_lt with rfl|h'
  · rcases hc with k|k|⟨k,_⟩
    · exact k.le
    · exact (h.ne k).elim
    · exact (k rfl).elim
  · exact (lt_time h').le

private lemma first_mem {A : Set Layer} (ha : A.Finite) (h : A.Nonempty) : ∃ t, IsLeast A t := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨t,ht,hle⟩ := ha.toFinset.exists_min_image id ⟨i,ha.mem_toFinset.mpr hi⟩
  exact ⟨t,ha.mem_toFinset.mp ht,fun _ hs => hle _ (ha.mem_toFinset.mpr hs)⟩

private lemma last_mem {A : Set Layer} (ha : A.Finite) (h : A.Nonempty) : ∃ t, IsGreatest A t := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨t,ht,hle⟩ := ha.toFinset.exists_max_image id ⟨i,ha.mem_toFinset.mpr hi⟩
  exact ⟨t,ha.mem_toFinset.mp ht,fun _ hs => hle _ (ha.mem_toFinset.mpr hs)⟩

/-- A path's first and last positions in a closed time strip can be
located using its finite word, even if the strip itself has real endpoints. -/
lemma limits (hn : regular m) (hp : path m a b p) (hs : Span a b)
    (u v : ℝ) (hu : a ≤ before u) (hv : after v ≤ b)
    (hc : p.On none c) (hc' : time c ∈ Icc u v) :
    (∃ x ∈ insert (before u) (Decision.post '' {d | d ∈ p.steps}),
      p.On none x ∧ time x ∈ Icc u v ∧ p.site x = p.site c ∧ x ≤ c) ∧
    ∃ x ∈ insert (after v) ((fun d : Decision => before (time d.post)) '' {d | d ∈ p.steps}),
      p.On none x ∧ time x ∈ Icc u v ∧ p.site x = p.site c ∧ c ≤ x := by
  have hf : {d | d ∈ p.steps}.Finite := List.finite_toSet _
  have h₁ := low hc.1 hc'.1
  have h₂ := high hc.1 hc'.2
  constructor
  · have hfin := ((hf.image Decision.post).insert (before u)).inter_of_left (Iic c)
    obtain ⟨x,⟨hx,hxc⟩,hmax⟩ := last_mem hfin ⟨before u,mem_insert _ _,h₁⟩
    have hux : before u ≤ x := hmax ⟨mem_insert _ _,h₁⟩
    have hx' : IsLayer none x := by
      rcases mem_insert_iff.mp hx with rfl|⟨d,hd,rfl⟩
      · exact pre_layer _ _
      · exact step_layer hp.1 hd
    refine ⟨x,hx,on_path hp hx' ⟨hu.trans hux,le_trans hxc (h₂.trans hv)⟩,
      ⟨time_le hux,(time_le hxc).trans hc'.2⟩,site_quiet hp.1.2.2.2.1 hxc ?_,hxc⟩
    exact fun d hd h => lt_of_not_ge fun k => h.not_ge (hmax ⟨Or.inr ⟨d,hd,rfl⟩,k⟩)
  · have hfin := ((hf.image fun d : Decision => before (time d.post)).insert (after v)).inter_of_left (Ici c)
    obtain ⟨x,⟨hx,hcx⟩,hmin⟩ := first_mem hfin ⟨after v,mem_insert _ _,h₂⟩
    have hxv : x ≤ after v := hmin ⟨mem_insert _ _,h₂⟩
    have hx' : IsLayer none x := by
      rcases mem_insert_iff.mp hx with rfl|⟨d,hd,rfl⟩
      · exact post_layer _ _
      · exact pre_layer _ _
    refine ⟨x,hx,on_path hp hx' ⟨(hu.trans h₁).trans hcx,hxv.trans hv⟩,
      ⟨hc'.1.trans (time_le hcx),time_le hxv⟩,(site_quiet hp.1.2.2.2.1 hcx ?_).symm,hcx⟩
    intro d hd hc₁
    obtain ⟨t,_,_,_,he,_⟩ := step_info hn hs hp hd
    rw [he] at hc₁ ⊢
    exact lt_of_le_of_lt (@hmin (pre t) ⟨Or.inr ⟨d,hd,congrArg (fun l => before (time l)) he⟩,edge hc.1 hc₁⟩)
      (pre_lt_post _)

structure Framed (Q : Box) : Prop where
  positive : 0 < Q.r
  start : pre Q.d.H ≤ Q.left
  stop : Q.right ≤ pre 0

lemma framed {o : Cut} {v D₀ C δ ε : ℝ} {w : Bool → History}
    (hr : 0 < Q.r) (ho : Q.Original o m v D₀ C δ ε w) : Q.Framed := by
  have h := abs_le.mp ho.1
  refine ⟨hr,lt_time ?_ |>.le,lt_time ?_ |>.le⟩
  · change -(Q.d.H:ℝ) < Q.b.1-15*Q.r-Q.d.H
    linarith [ho.2.2.1]
  · change Q.b.1+9*Q.r-Q.d.H < -(↑(0:Time):ℝ)
    rw [NNReal.coe_zero]
    linarith [ho.2.2.2.1]

def lo (Q : Box) := Q.b.1 - 6*Q.r - Q.d.H
def hi (Q : Box) := Q.b.1 + 6*Q.r - Q.d.H

lemma Framed.before_lo (h : Q.Framed) : Q.left < before Q.lo := by
  apply lt_time
  change Q.b.1-15*Q.r-Q.d.H < Q.b.1-6*Q.r-Q.d.H
  linarith [h.positive]

lemma Framed.after_hi (h : Q.Framed) : after Q.hi < Q.right := by
  apply lt_time
  change Q.b.1+6*Q.r-Q.d.H < Q.b.1+9*Q.r-Q.d.H
  linarith [h.positive]

lemma strip : |age Q.d c - Q.b.1| ≤ 6*Q.r ↔ time c ∈ Icc Q.lo Q.hi := by
  rw [abs_le,mem_Icc]; unfold age lo hi
  constructor <;> intro h <;> constructor <;> linarith

lemma extrema (hn : regular m) (hf : Q.Framed) (hp : path m (pre Q.d.H) (pre 0) p)
    (ho : (Q.visits p).Nonempty) :
    (∃ a, IsLeast (Q.visits p) a) ∧ ∃ b, IsGreatest (Q.visits p) b := by
  have hs : Span (pre Q.d.H) (pre 0) :=
    span_pre bot_le
  have hh (c : Layer) (hc : c ∈ Q.visits p) := limits hn hp hs Q.lo Q.hi
    (hf.start.trans hf.before_lo.le) (hf.after_hi.le.trans hf.stop) hc.1 (strip.mp hc.2.2.1)
  have hvisit {c x : Layer} (hc : c ∈ Q.visits p) (hx : p.On none x)
      (ht : time x ∈ Icc Q.lo Q.hi) (he : p.site x = p.site c) : x ∈ Q.visits p :=
    ⟨hx,hx.1,strip.mpr ht,by rw [he];exact hc.2.2.2⟩
  have hfin : {d | d ∈ p.steps}.Finite := List.finite_toSet _
  obtain ⟨z,hz⟩ := ho
  constructor
  · have h := ((hfin.image Decision.post).insert (before Q.lo)).inter_of_left (Q.visits p)
    obtain ⟨x,hx,hp',ht,he,_⟩ := (hh _ hz).1
    obtain ⟨a,ha,hl⟩ := first_mem h ⟨x,hx,hvisit hz hp' ht he⟩
    refine ⟨a,ha.2,?_⟩
    intro c hc
    obtain ⟨y,hy,hy',ht',he',hle⟩ := (hh c hc).1
    exact (hl ⟨hy,hvisit hc hy' ht' he'⟩).trans hle
  · have h := ((hfin.image fun d => before (time d.post)).insert (after Q.hi)).inter_of_left
      (Q.visits p)
    obtain ⟨x,hx,hp',ht,he,_⟩ := (hh _ hz).2
    obtain ⟨a,ha,hl⟩ := last_mem h ⟨x,hx,hvisit hz hp' ht he⟩
    refine ⟨a,ha.2,?_⟩
    intro c hc
    obtain ⟨y,hy,hy',ht',he',hle⟩ := (hh c hc).2
    exact hle.trans (hl ⟨hy,hvisit hc hy' ht' he'⟩)

end TetrominoDeposition.Sh.Upright.Refill.Box
