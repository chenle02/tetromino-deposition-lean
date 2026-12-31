/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchSwap.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Shells.Variables.PathCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X : AxisZ} {o : ZeroOption} {p q r t : History} {a b c d : Layer} {x y z : ℤ}

/-- A joined path has the sites of its two parts. -/
lemma join_sites (hc : Cutting X) (hp : Endpoints X o a b x y p) (hq : Endpoints X o b c y z q) :
    (∀ e ∈ Icc a b, (p.join q).site e = p.site e) ∧
      ∀ e ∈ Icc b c, (p.join q).site e = q.site e := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  rcases hq with ⟨⟨hq,hb,rfl⟩,h,rfl⟩
  obtain ⟨hj,_,hl,hr⟩ := hc.2.2 p q o hp hq hb.symm h.symm
  have h0 := on_first hj.1
  have h1 : (p.join q).On o p.last := ⟨hp.2.1,hp.2.2.1,hb.symm.trans_le hq.2.2.1⟩
  have h2 := on_last hj.1
  constructor
  · intro e he
    have hs := cut_site hc hj.1 h0 h1 he
    change ((p.join q).restrict p.first p.last).site e = _ at hs
    rw [hl] at hs
    exact hs.symm
  · intro e he
    have hs := cut_site hc hj.1 h1 h2 he
    change ((p.join q).restrict p.last q.last).site e = _ at hs
    rw [← hb] at hs
    rw [hr] at hs
    exact hs.symm

/-- Follow p up to c, then the connecting piece r, then q from d on. -/
def detour (p r q : History) (c d : Layer) : History :=
  (p.restrict p.first c).join (r.join (q.restrict d q.last))

/-- The detour is a path, with the sites of p up to c and those of q from d on. -/
theorem detour_path (hc : Cutting X) (hp : p.Valid X o) (hq : q.Valid X o) (h1 : p.On o c)
    (h2 : q.On o d) (hr : Endpoints X o c d (p.site c) (q.site d) r) :
    Endpoints X o p.first q.last p.start q.finish (detour p r q c d) ∧
      (∀ e ∈ Icc p.first c, (detour p r q c d).site e = p.site e) ∧
      ∀ e ∈ Icc d q.last, (detour p r q c d).site e = q.site e := by
  have e1 := cut_endpoints hc hp (on_first hp) h1 h1.2.1
  have e2 := cut_endpoints hc hq h2 (on_last hq) h2.2.2
  have e3 := join_endpoints hc hr e2
  have hcd : c ≤ d := hr.1.2.1.symm.trans_le (hr.1.1.2.2.1.trans_eq hr.1.2.2)
  have hj := join_endpoints hc e1 e3
  have hs : p.site p.first = p.start := congrArg History.start (hc.2.1 p o hp c h1)
  refine ⟨⟨hj.1,hj.2.1.trans hs,hj.2.2⟩,fun e he => ?_,fun e he => ?_⟩
  · exact ((join_sites hc e1 e3).1 e he).trans (cut_site hc hp (on_first hp) h1 he)
  · exact ((join_sites hc e1 e3).2 e ⟨hcd.trans he.1,he.2⟩).trans
      (((join_sites hc hr e2).2 e he).trans (cut_site hc hq h2 (on_last hq) he))

lemma detour_cost (hr : r.first = c) (hd : r.last = d) (v : ℝ) :
    (cost v (detour p r q c d)) =
      (cost v (p.restrict p.first c)) + (cost v r) + (cost v (q.restrict d q.last)) := by
  rw [detour,cost_join v (show c = r.first from hr.symm),cost_join v (show r.last = d from hd)]
  ring

/-- Exchange both continuations. The sum of the costs changes by the two connecting
pieces in place of the two pieces that they replace. -/
theorem swap_cost (hc : Cutting X) (hp : p.Valid X o) (hq : q.Valid X o) (hcd : c ≤ d)
    (p1 : p.On o c) (p2 : p.On o d) (q1 : q.On o c) (q2 : q.On o d)
    (hr : r.first = c ∧ r.last = d) (ht : t.first = c ∧ t.last = d) (v : ℝ) :
    (cost v (detour p r q c d)) + (cost v (detour q t p c d)) = (cost v p) + (cost v q) +
      ((cost v r) - (cost v (p.restrict c d))) + ((cost v t) - (cost v (q.restrict c d))) := by
  rw [detour_cost hr.1 hr.2,detour_cost ht.1 ht.2,cost_split hc hp p1 v,cost_split hc hq q1 v,
    cut_cost hc hp p1 p2 (on_last hp) hcd p2.2.2 v,cut_cost hc hq q1 q2 (on_last hq) hcd q2.2.2 v]
  ring

/-- If the detours cost at least m and m', their slacks are at most the slacks of p
and q together with the losses ε and ε' of the connecting pieces. -/
theorem swap_slack (hc : Cutting X) (hp : p.Valid X o) (hq : q.Valid X o) (hcd : c ≤ d)
    (p1 : p.On o c) (p2 : p.On o d) (q1 : q.On o c) (q2 : q.On o d)
    (hr : r.first = c ∧ r.last = d) (ht : t.first = c ∧ t.last = d) {v m m' s s' ε ε' : ℝ}
    (hm : m ≤ (cost v (detour p r q c d))) (hm' : m' ≤ (cost v (detour q t p c d)))
    (hs : (cost v p) ≤ m+s) (hs' : (cost v q) ≤ m'+s')
    (he : (cost v r) ≤ (cost v (p.restrict c d)) + ε) (he' : (cost v t) ≤ (cost v (q.restrict c d)) + ε') :
    (cost v (detour p r q c d)) ≤ m + (s+s'+ε+ε') ∧
      (cost v (detour q t p c d)) ≤ m' + (s+s'+ε+ε') := by
  have h := swap_cost hc hp hq hcd p1 p2 q1 q2 hr ht v
  constructor <;> linarith

end TetrominoDeposition.Sh.Upright.MatchPort
