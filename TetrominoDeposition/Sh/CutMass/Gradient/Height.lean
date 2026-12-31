/- Le Chen. B2–B4. The deterministic comparison on each physical clock block, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Gradient.Walk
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

namespace Gradient

open CuttingPlanarity

variable {n : Counts} {a b : Layer} {c s : Time} {x y : ℤ} {k : ℕ}

/-- Retain the endpoint of the waiting path constructed in Sh/Anchor/Finite.lean, path_exists–79. -/
lemma waiting (hn : good n) (hab : Span a b) (i : ℤ) :
    ∃ p, path n a b p ∧ p.start = i ∧ p.finish = i := by
  let J := (LineInput.finite_times (axis_regular hn.1) a b i).toFinset
  let f := fun t => Decision.mk (after t) (some (i,true)) 0
  let p := History.mk a b i (J.sort.map f)
  have ho : Ordered p.steps := by
    apply List.pairwise_map.mpr
    have hs : J.sort.Pairwise (· < ·) := J.sortedLT_sort.pairwise
    exact hs.imp (fun {_ _} h => Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  have hs (c : Layer) : p.site c = i := by
    rw [site_delta ho]
    have hd : ∀ d ∈ past p.steps c, d.move = 0 := by
      intro d hd
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
      rfl
    have hz : CuttingPlanarity.delta (past p.steps c) = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hx
      exact hd d hd'
    rw [hz,add_zero]
  have hm (t : ℝ) : t ∈ J.sort ↔
      a ≤ before t ∧ after t ≤ b ∧ ∃ e, Launch (axis n) t (i,e) := by simp [J]
  refine ⟨p,⟨⟨hab.1,hab.2.1,hab.2.2.1,ho,?_,?_⟩,rfl,rfl⟩,rfl,hs _⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    obtain ⟨ha,hb,e,he⟩ := (hm r).mp hr
    have hreq : Required (axis n) none i (before r) (after r) (some (i,e)) :=
      .inl ⟨_,_,he,rfl,rfl,rfl⟩
    obtain ⟨t,ht,hb',hc',hz⟩ := (required hn.1 (hb.trans hab.2.2.2)).mp hreq
    refine ⟨?_,hb,before r,ha,?_⟩
    · change (0 : ℤ) ∈ readers (Cell.cell true)
      simp [(Cell.cell_data true).2.1]
    · rw [hs]
      exact (required hn.1 (hb.trans hab.2.2.2)).mpr ⟨t,ht,hb',hc',rfl⟩
  · intro x y z hx hy hr
    rw [hs] at hr
    obtain ⟨t,ht,rfl,rfl,rfl⟩ := (required hn.1 (hy.trans hab.2.2.2)).mp hr
    have hm' := (hm (-(t : ℝ))).mpr ⟨hx,hy,true,(launch_pre hn.1 _ _ _).mpr ⟨ht,rfl⟩⟩
    exact ⟨f _,List.mem_map.mpr ⟨_,hm',rfl⟩,rfl,rfl⟩

def value (n : Counts) (a : Layer) (y : ℤ) :=
  (continuation n a (post 0) y).unbotD 0

lemma winner (hn : good n) (ha : Span a (post 0)) (y : ℤ) :
    ∃ p, path n a (post 0) p ∧ p.start = y ∧ pay p = value n a y ∧
      ∀ q, path n a (post 0) q → q.start = y → pay q ≤ pay p := by
  obtain ⟨v,hv,⟨p,hp,hy,rfl⟩,hmax⟩ := cont_max hn ha y
  exact ⟨p,hp,hy,by simp [value,hv],fun q hq h => hmax ⟨q,hq,h,rfl⟩⟩

lemma nonneg (hn : good n) (ha : Span a (post 0)) (y : ℤ) : 0 ≤ value n a y := by
  obtain ⟨p,_,_,he,_⟩ := winner hn ha y
  rw [← he,pay]; positivity

lemma le_value (hn : good n) (ha : Span a (post 0)) {p : History}
    (hp : path n a (post 0) p) (hy : p.start = y) : pay p ≤ value n a y := by
  obtain ⟨q,_,_,he,hmax⟩ := winner hn ha y
  exact (hmax _ hp hy).trans_eq he

lemma via (hn : good n) (ha : Span a (post 0)) (hb : Span b (post 0))
    {p : History} (hp : path n a b p) (hx : p.start = x) (hy : p.finish = y) :
    value n b y ≤ value n a x := by
  obtain ⟨q,hq,hi,he,_⟩ := winner hn hb y
  have h := le_value hn ha (glue hp hq (hy.trans hi.symm)).1 hx
  rw [pay_join,he] at h
  exact (le_add_of_nonneg_left (show 0 ≤ pay p by unfold pay; positivity)).trans h

lemma mono (hn : good n) (ha : Span a (post 0)) (hb : Span b (post 0))
    (hab : a ≤ b) (x : ℤ) : value n b x ≤ value n a x := by
  obtain ⟨p,hp,hx,hy⟩ := waiting hn ⟨ha.1,hb.1,hab,hb.2.2.1⟩ x
  exact via hn ha hb hp hx hy

lemma to_end (s : Time) : Span (pre s) (post 0) :=
  ⟨(span_instant s).1,(span_instant 0).2.1,(pre_le_post s).trans (post_zero s),le_rfl⟩

lemma at_zero (hn : good n) (x : ℤ) : value n (pre 0) x = 0 := by
  obtain ⟨p,hp,_,he,_⟩ := winner hn (to_end 0) x
  have h := instant_only hn.1 hp
  rw [ite_eq_right (show ¬ ring n p.start 0 from fun h => lt_irrefl _ h.1)] at h
  exact he.symm.trans h.2

lemma divide (hn : good n) (hsc : s ≤ c)
    (hdep : ¬chain n s (k+1) y (Ioc s c)) {p : History}
    (hp : path n (pre c) (post 0) p) (hy : p.start = y) :
    pay p ≤ k + value n (pre s) (p.site (pre s)) := by
  have hi : pre s ∈ Icc (pre c) (post 0) := ⟨(span_pre hsc).2.2.1,(to_end s).2.2.1⟩
  obtain ⟨h₁,h₂,_,hx,_⟩ := cut_path hp (to_end s).1 hi
  rw [pay_split hp (on_path hp (to_end s).1 hi)]
  exact add_le_add (short hn hsc h₁ (hx.trans hy) hdep) (le_value hn (to_end s) h₂ rfl)

lemma low (hn : good n) (ha : Span a (post 0)) (hc : pre c ≤ a)
    (hdep : ¬chain n 0 (k+1) y (Ioc 0 c)) : value n a y ≤ k := by
  obtain ⟨p,hp,hy,he,_⟩ := winner hn (to_end c) y
  have h := divide hn (show (0:Time) ≤ c from bot_le) hdep hp hy
  rw [at_zero hn,add_zero,he] at h
  exact (mono hn (to_end c) ha hc y).trans h

lemma compare {m : ℕ} {R : ℝ} (hn : good n) (ha : Span a (post 0)) (hc : pre c ≤ a)
    (hs : a ≤ pre (s + m)) (hsc : s ≤ c)
    (hdep : ¬chain n s (k+1) y (Ioc s c))
    (hfar : ∀ p, path n (pre c) (post 0) p → p.start = y →
      (∀ q, path n (pre c) (post 0) q → q.start = y → pay q ≤ pay p) →
      |(p.site (pre s) : ℝ) - y| ≤ R)
    (hmiss : ∀ z : ℤ, |(z : ℝ) - y| ≤ R →
      0 ≤ Cell.passage n (Cell.marks full) s (s + m) z x) :
    value n a y ≤ k + value n a x := by
  obtain ⟨p,hp,hy,he,hmax⟩ := winner hn (to_end c) y
  obtain ⟨q,hq,hx,hz⟩ := connect hn le_self_add (hmiss _ (hfar _ hp hy hmax))
  have hl := (via hn (to_end _) (to_end s) hq hx hz).trans (mono hn ha (to_end _) hs x)
  exact (mono hn (to_end c) ha hc y).trans
    (he.symm.trans_le ((divide hn hsc hdep hp hy).trans (add_le_add le_rfl hl)))

end Gradient

end TetrominoDeposition.Sh.Cuts.Parts
