/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchWrong.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Apart

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q r u : History} {a b : Layer} {c c' g : ℝ} {i y : ℤ}

/-- The site i is offered to the class J at the value g. -/
def Offered (s : System) (J : Bool) (i : ℤ) (g : ℝ) : Prop :=
  ∃ k, (s.offers J).site k = i + s.cut.2 ∧ g = (s.offers J).offer k

/-- Follow the prefix u up to a, the connecting piece r up to b, then q. -/
def follow (u r q : History) (b : Layer) : History := u.join (r.join (q.restrict b q.last))

lemma follow_reward (u r q : History) (b : Layer) :
    ((pay (follow u r q b)) : ℝ) = (pay u) + (pay r) + (pay (q.restrict b q.last)) := by
  rw [follow,pay_join,pay_join,add_assoc]

/-- The completed prefix runs in its class and has the sites of q from b on. -/
theorem follow_runs (hc : Cutting s.axis) (hu : Endpoints s.axis none (before (-s.cut.1)) a i y u)
    (ho : Offered s J i g) (hq : s.Runs none J' q c') (hb : q.On none b)
    (hr : Endpoints s.axis none a b y (q.site b) r) :
    s.Runs none J (follow u r q b) g ∧
      ∀ d ∈ Icc b q.last, (follow u r q b).site d = q.site d := by
  have e2 := cut_endpoints hc hq.1.1 hb (on_last hq.1.1) hb.2.2
  have e3 := join_endpoints hc hr e2
  have e4 := join_endpoints hc hu e3
  have hab : a ≤ b := hr.1.2.1.symm.trans_le (hr.1.1.2.2.1.trans_eq hr.1.2.2)
  refine ⟨runs_offer.mpr ⟨⟨e4.1.1,e4.1.2.1,e4.1.2.2.trans hq.1.2.2⟩,?_⟩,fun d hd => ?_⟩
  · obtain ⟨k,hk,rfl⟩ := ho
    exact ⟨k,hk.trans (congrArg (· + s.cut.2) e4.2.1.symm),rfl⟩
  · exact ((join_sites hc hu e3).2 d ⟨hab.trans hd.1,hd.2⟩).trans
      (((join_sites hc hr e2).2 d hd).trans (cut_site hc hq.1.1 hb (on_last hq.1.1) hd))

/-- The first bound of E:tt-wrong: the completed prefix has nonnegative slack. -/
theorem follow_best (hA : (Able s)) (hc : Cutting s.axis)
    (hu : Endpoints s.axis none (before (-s.cut.1)) a i y u) (ho : Offered s J i g)
    (hq : s.Runs none J' q c') (hb : q.On none b)
    (hr : Endpoints s.axis none a b y (q.site b) r) :
    g + ((pay u) + (pay r) + (pay (q.restrict b q.last))) ≤ (Windows.best s J) := by
  have h := runs_best hA (follow_runs hc hu ho hq hb hr).1
  rwa [follow_reward] at h

/-- The second bound of E:tt-wrong. Let p be a witness of J that does not meet q in an
interval of length r/16 after b. Then the prefix completed along q has slack more than ξ. -/
theorem follow_wrong (hc : Cutting s.axis)
    (hu : Endpoints s.axis none (before (-s.cut.1)) a i y u) (ho : Offered s J i g)
    (hq : s.Runs none J' q c') (hb : q.On none b)
    (hr : Endpoints s.axis none a b y (q.site b) r)
    {ρ W B D₀ ξ ξ' w x z : ℝ} (hm : MeetsMany s ρ W B D₀ ξ ξ' w)
    (hp : Tame s J (ξ*B) (8*ρ) (D₀*W) p)
    (hK : (Windows.best s J) - ξ*B ≤ g + (pay (follow u r q b)) →
      ∀ d, (follow u r q b).On none d → |time d| ≤ 8*ρ →
        |((follow u r q b).site d : ℝ)| ≤ D₀*W)
    (hx : -(4*ρ) ≤ x) (hz : z ≤ 4*ρ) (hxz : ρ/16 ≤ z-x) (hbx : time b ≤ x)
    (hn : ∀ d, time d ∈ Ioo x z → ¬ p.MeetsAt q none d) :
    g + ((pay u) + (pay r) + (pay (q.restrict b q.last))) < (Windows.best s J) - ξ*B := by
  rw [← follow_reward]
  by_contra h
  rw [not_lt] at h
  obtain ⟨hf,hs⟩ := follow_runs hc hu ho hq hb hr
  obtain ⟨d,hd,m1,m2,m3⟩ := (hm J p _).1 hp ⟨g,hf,h,hK h⟩ x z hx (by linarith) hxz
  have hbd : b ≤ d := by
    by_contra h'
    exact absurd (time_le (not_le.mp h').le) (not_le.mpr (hbx.trans_lt hd.1))
  have hl : d ≤ q.last := m2.2.2
  exact hn d hd ⟨m1,⟨m1.1,hb.2.1.trans hbd,hl⟩,m3.trans (hs d ⟨hbd,hl⟩)⟩

end TetrominoDeposition.Sh.Upright.MatchPort
