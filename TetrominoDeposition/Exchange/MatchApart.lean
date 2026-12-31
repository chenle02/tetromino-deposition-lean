/-
Le Chen. Two paths of small slack whose continuations can be exchanged cheaply meet after
the exchange. Book, Chapter 16, E:tt-separated.
-/
module

public import TetrominoDeposition.Exchange.OptionsStays
public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Exchange.MatchSwap

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q r t : History} {a b : Layer} {c c' : ℝ}

/-- No ordinary path of a class exceeds the best value of the class. -/
theorem runs_best (hA : s.Admissible) (h : s.Runs none J p c) : c + p.reward ≤ s.best J := by
  obtain ⟨hv,j,hj,rfl⟩ := runs_offer.mp h
  have h1 := toPast_across hA hv le_rfl le_rfl
  have e3 : moveLayer (-s.rest) (before (-s.cut.1)) = before (-(s.hor.toNNReal:ℝ)) := by
    rw [moveLayer_before,hor_coe hA,rest]; congr 1; ring
  have e4 : moveLayer (-s.rest) (before s.rest) = before (0:ℝ) := by
    rw [moveLayer_before]; simp
  rw [e3,e4] at h1
  have h2 := le_best (l := s.offers J) (k := j) hA.good h1 (by rw [toPast_start]; exact hj)
  rwa [toPast_reward,offers_best] at h2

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
theorem detour_slack (hA : s.Admissible) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b)
    (hr : Endpoints s.axis none a b (p.site a) (q.site b) r)
    (ht : Endpoints s.axis none a b (q.site a) (p.site b) t) {e e' ε ε' : ℝ}
    (he : s.best J - e ≤ c + p.reward) (he' : s.best J' - e' ≤ c' + q.reward)
    (hl : (p.restrict a b).reward - ε ≤ r.reward) (hl' : (q.restrict a b).reward - ε' ≤ t.reward) :
    s.best J - (e+e'+ε+ε') ≤ c + (detour p r q a b).reward := by
  have h1 := runs_best hA (detour_runs hc hq hp q1 p2 ht)
  have h2 := swap_cost hc hp.1.1 hq.1.1 hab p1 p2 q1 q2 hr.1.2 ht.1.2 0
  simp only [History.cost,zero_mul,zero_sub] at h2
  linarith

/-- By test 3 the exchange makes p and q meet in every later interval of length r/16.
So the connecting pieces between disjoint paths of small slack are not both cheap. -/
theorem meet_after (hA : s.Admissible) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b)
    (hr : Endpoints s.axis none a b (p.site a) (q.site b) r)
    (ht : Endpoints s.axis none a b (q.site a) (p.site b) t) {e e' ε ε' : ℝ}
    (he : s.best J - e ≤ c + p.reward) (he' : s.best J' - e' ≤ c' + q.reward)
    (hl : (p.restrict a b).reward - ε ≤ r.reward) (hl' : (q.restrict a b).reward - ε' ≤ t.reward)
    {ρ W B D₀ ξ ξ' w x z : ℝ} (hm : s.MeetsMany ρ W B D₀ ξ ξ' w)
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

end TetrominoDeposition.Exchange.Match
