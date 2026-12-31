/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchApart.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.OptionsStays
public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Sh.UprightMatch.Swap

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q r t : History} {a b : Layer} {c c' : ℝ}

/-- The detour of p runs in the class of p, with the same offer. -/
theorem detour_runs (hc : Cutting s.axis) (hp : s.Runs none J p c) (hq : s.Runs none J' q c')
    (h1 : p.On none a) (h2 : q.On none b)
    (hr : Endpoints s.axis none a b (p.site a) (q.site b) r) :
    s.Runs none J (detour p r q a b) c := by
  have h := (detour_path hc hp.1.1 hq.1.1 h1 h2 hr).1
  have hs : (detour p r q a b).start = p.start := h.2.1
  refine ⟨⟨h.1.1,h.1.2.1.trans hp.1.2.1,h.1.2.2.trans hq.1.2.2⟩,?_⟩
  have h3 := hp.2
  cases J <;> simpa only [hs] using h3

/-- The slack of the detour, in rewards. -/
theorem detour_slack (hA : (Able s)) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b)
    (hr : Endpoints s.axis none a b (p.site a) (q.site b) r)
    (ht : Endpoints s.axis none a b (q.site a) (p.site b) t) {e e' ε ε' : ℝ}
    (he : (Windows.best s J) - e ≤ c + (pay p)) (he' : (Windows.best s J') - e' ≤ c' + (pay q))
    (hl : (pay (p.restrict a b)) - ε ≤ (pay r)) (hl' : (pay (q.restrict a b)) - ε' ≤ (pay t)) :
    (Windows.best s J) - (e+e'+ε+ε') ≤ c + (pay (detour p r q a b)) := by
  have h1 := runs_best hA (detour_runs hc hq hp q1 p2 ht)
  have h2 := swap_cost hc hp.1.1 hq.1.1 hab p1 p2 q1 q2 hr.1.2 ht.1.2 0
  simp only [cost,zero_mul,zero_sub] at h2
  linarith

/-- By test 3 the exchange makes p and q meet in every later interval of length r/16.
So the connecting pieces between disjoint paths of small slack are not both cheap. -/
theorem meet_after (hA : (Able s)) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b)
    (hr : Endpoints s.axis none a b (p.site a) (q.site b) r)
    (ht : Endpoints s.axis none a b (q.site a) (p.site b) t) {e e' ε ε' : ℝ}
    (he : (Windows.best s J) - e ≤ c + (pay p)) (he' : (Windows.best s J') - e' ≤ c' + (pay q))
    (hl : (pay (p.restrict a b)) - ε ≤ (pay r)) (hl' : (pay (q.restrict a b)) - ε' ≤ (pay t))
    {ρ W B D₀ ξ ξ' w x z : ℝ} (hm : MeetsMany s ρ W B D₀ ξ ξ' w)
    (h0 : e ≤ ξ*B) (hs : e+e'+ε+ε' ≤ ξ*B)
    (hK : ∀ d, p.On none d → |time d| ≤ 8*ρ → |(p.site d : ℝ)| ≤ D₀*W)
    (hK' : ∀ d, (detour p r q a b).On none d → |time d| ≤ 8*ρ →
      |((detour p r q a b).site d : ℝ)| ≤ D₀*W)
    (hx : -(4*ρ) ≤ x) (hz : z ≤ 4*ρ) (hxz : ρ/16 ≤ z-x) (hb : time b ≤ x) :
    ∃ d, time d ∈ Ioo x z ∧ p.MeetsAt q none d := by
  have h1 := detour_runs hc hp hq p1 q2 hr
  have h2 := detour_slack hA hc hp hq hab p1 p2 q1 q2 hr ht he he' hl hl'
  obtain ⟨d,hd,m1,m2,m3⟩ := (hm J p (detour p r q a b)).1 ⟨c,hp,by linarith,hK⟩
    ⟨c,h1,by linarith,hK'⟩ x z hx (by linarith) hxz
  have hbd : b ≤ d := by
    by_contra h
    exact absurd (time_le (not_le.mp h).le) (not_le.mpr (hb.trans_lt hd.1))
  have hl : d ≤ q.last := m1.2.2.trans_eq (hp.1.2.2.trans hq.1.2.2.symm)
  exact ⟨d,hd,m1,⟨m1.1,q2.2.1.trans hbd,hl⟩,
    m3.trans ((detour_path hc hp.1.1 hq.1.1 p1 q2 hr).2.2 d ⟨hbd,hl⟩)⟩

end TetrominoDeposition.Sh.Upright.MatchPort
