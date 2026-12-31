/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchCrude.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Outer
public import TetrominoDeposition.Exchange.OptionsMiddle

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Exchange.System

variable {X : AxisZ} {o : ZeroOption} {s : System} {J J' : Bool} {p q u w : History}
  {a b c d : Layer} {i y z : ℤ} {g c' v : ℝ}

/-- An ordinary path on one side of zero is a path under every option. -/
lemma ordinary_outer (hp : p.Across X none a c) (h : c ≤ before 0 ∨ after 0 ≤ a) :
    p.Across X o a c := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,rfl,rfl⟩ := hp
  have hl : ∀ {m : Layer}, IsLayer none m → IsLayer o m := by
    rintro m (h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd rfl h.1
  have hn : ∀ {i a b z}, Required X none i a b z → Required X o i a b z := by
    rintro i a b z (h' | ⟨_,h',_⟩ | ⟨_,h',_⟩)
    · exact .inl h'
    · cases h'
    · cases h'
  refine ⟨⟨hl h1,hl h2,h3,h4,fun d hd => ?_,fun a b z ha hb hr => ?_⟩,rfl,rfl⟩
  · obtain ⟨u1,u2,a,u3,u4⟩ := h5 d hd
    exact ⟨u1,u2,a,u3,hn u4⟩
  · refine h6 a b z ha hb ?_
    rcases hr with h' | ⟨_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl,_⟩
    · exact .inl h'
    · rcases h with h | h
      · exact absurd (hb.trans h) (not_le.mpr Exchange.before_between)
      · exact absurd (h.trans ha)
          (not_le.mpr (Exchange.before_between.trans Exchange.between_after))
    · rcases h with h | h
      · exact absurd (hb.trans h)
          (not_le.mpr (Exchange.before_between.trans Exchange.between_after))
      · exact absurd (h.trans ha) (not_le.mpr Exchange.between_after)

/-- A connection of cost at most L B, under any option. -/
lemma cheap_join {ρ W B T K gap L δ η : ℝ} (hC : Swaps.Connections X o v ρ W B T K gap L δ η)
    (h : Separated o ρ W T K gap a b y z) :
    ∃ r, Endpoints X o a b y z r ∧ (cost v r) ≤ L*B := by
  obtain ⟨⟨m,hm,hL⟩,_⟩ := hC a b y z h
  obtain ⟨r,hr,e,_⟩ := hm
  exact ⟨r,hr,e.trans_le ((le_abs_self m).trans hL)⟩

/-- Test 2 in costs: a full path under the option costs at least the least cost of its
class, less τ. -/
lemma run_low {τ : ℝ} (hb : ∀ J p c, s.Runs o J p c → c + (pay p) ≤ (Windows.best s J) + τ)
    (hp : Endpoints s.axis o (before (-s.cut.1)) (before s.rest) i z p)
    (ho : Offered s J i g) : classCost s v J - τ ≤ (cost v p) - g := by
  have h := hb J p g (runs_offer.mpr ⟨hp.1,by rw [hp.2.1]; exact ho⟩)
  have e : (cost v p) = v*(s.rest + s.cut.1) - (pay p) := by
    rw [cost,History.duration,hp.1.2.1,hp.1.2.2]
    change v*(s.rest - -s.cut.1) - _ = _
    ring
  rw [classCost,e]
  linarith

/-- The prefix of a path with option o is completed to the layer b of the witness q. -/
theorem prefix_any (hc : Cutting s.axis) {τ : ℝ}
    (hbest : ∀ J p c, s.Runs o J p c → c + (pay p) ≤ (Windows.best s J) + τ)
    (hu : Endpoints s.axis o (before (-s.cut.1)) a i y u) (ho : Offered s J i g)
    (hq : s.Runs none J' q c') (q2 : q.On none b) (hb : after 0 ≤ b)
    {ρ W B T K gap L δ η : ℝ} (hC : Swaps.Connections s.axis o v ρ W B T K gap L δ η)
    (h : Separated o ρ W T K gap a b y (q.site b)) :
    classCost s v J - (cost v (q.restrict b q.last)) - (L*B+τ) ≤ (cost v u) - g := by
  obtain ⟨r,hr,cr⟩ := cheap_join hC h
  have e2 := cut_endpoints hc hq.1.1 q2 (on_last hq.1.1) q2.2.2
  obtain ⟨g1,c1⟩ := glue hc hr ⟨ordinary_outer e2.1 (.inr hb),e2.2⟩ v
  obtain ⟨g2,c2⟩ := glue hc hu g1 v
  rw [hq.1.2.2] at g2 c1 c2 ⊢
  have h3 := run_low (v := v) hbest g2 ho
  linarith

/-- The suffix of a path with option o is started along the witness q up to the layer b.
The reference is the cost of q from the layer d on. -/
theorem suffix_any (hc : Cutting s.axis) {τ x : ℝ}
    (hbest : ∀ J p c, s.Runs o J p c → c + (pay p) ≤ (Windows.best s J) + τ)
    (hw : Endpoints s.axis o a (before s.rest) y z w)
    (hq : s.Runs none J' q c') (hx : (Windows.best s J') - x ≤ c' + (pay q))
    (q1 : q.On none b) (hb : b ≤ before 0) (q2 : q.On none d) (hbd : b ≤ d)
    {ρ W B T K gap L δ η : ℝ} (hC : Swaps.Connections s.axis o v ρ W B T K gap L δ η)
    (h : Separated o ρ W T K gap b a (q.site b) y)
    (hm : -(L*B) ≤ (cost v (q.restrict b d))) :
    (cost v (q.restrict d q.last)) - (2*(L*B)+τ+x) ≤ (cost v w) := by
  obtain ⟨r,hr,cr⟩ := cheap_join hC h
  have e1 := cut_endpoints hc hq.1.1 (on_first hq.1.1) q1 q1.2.1
  obtain ⟨g1,c1⟩ := glue hc hr hw v
  obtain ⟨g2,c2⟩ := glue hc ⟨ordinary_outer e1.1 (.inl hb),e1.2⟩ g1 v
  have hs : q.site q.first = q.start :=
    congrArg History.start (hc.2.1 q none hq.1.1 b q1)
  obtain ⟨_,k,hk,rfl⟩ := runs_offer.mp hq
  rw [hq.1.2.1] at g2
  have h3 := run_low (v := v) hbest g2 (J := J') ⟨k,by
    rw [← hq.1.2.1,hs]
    exact hk,rfl⟩
  rw [hq.1.2.1] at c2 hs
  have h4 := cost_split hc hq.1.1 q1 v
  have h5 := cut_cost hc hq.1.1 q1 q2 (on_last hq.1.1) hbd q2.2.2 v
  have e : (cost v q) = v*(s.rest + s.cut.1) - (pay q) := by
    rw [cost,History.duration,hq.1.2.1,hq.1.2.2]
    change v*(s.rest - -s.cut.1) - _ = _
    ring
  rw [hq.1.2.1] at h4
  rw [classCost] at h3
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
