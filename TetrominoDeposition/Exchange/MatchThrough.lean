/-
Le Chen. The changed system. One comparison path through a window site shows that the
entry there is present, and that the best path to it completes at no more than the cost of the
comparison. Book, Chapter 16: "minimize the prefix cost in the changed assignment to any
prescribed b, and attach its best ordinary continuation".
-/
module

public import TetrominoDeposition.Exchange.MatchFill
public import TetrominoDeposition.Exchange.MatchCompare

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables CuttingPlanarity

variable {t : System} {J : Bool} {g v M m : ℝ} {i x₀ : ℤ}

/-- A path of the class J with offer g through the site i at the time m, in two parts, whose
normalized cost is at most M. -/
def Through (t : System) (v : ℝ) (J : Bool) (m : ℝ) (i : ℤ) (g M : ℝ) : Prop :=
  ∃ x₀ y u w, Windows.Offered t J x₀ g ∧
    Endpoints t.axis none (before (-t.cut.1)) (before m) x₀ i u ∧
    Endpoints t.axis none (before m) (before t.rest) i y w ∧ u.cost v - g + w.cost v ≤ M

theorem entry_through (ht : t.Admissible) (hm : 0 ≤ m) (h0 : m ≤ t.cut.1)
    (h : Through t v J (-m) i g M) :
    t.arrival m J i ≠ ⊥ ∧ ∀ c p, BestEntry t m J i c p → ∃ P, t.Runs none J P c ∧
      P.cost v - c ≤ M ∧ ∀ d ∈ Icc p.first (before (-m)), P.site d = p.site d := by
  have hc := cutting t.axis
  obtain ⟨x₀,y,u,w,ho,hu,hw,hM⟩ := h
  have h1 := Windows.le_arrival ht hm h0 ho hu
  refine ⟨fun e => absurd (le_bot_iff.mp (e ▸ h1)) WithBot.coe_ne_bot,fun c p ⟨op,hp,ep⟩ => ?_⟩
  rw [ep] at h1
  have h2 : g + (u.reward:ℝ) ≤ c + p.reward := WithBot.coe_le_coe.mp h1
  obtain ⟨gP,cP⟩ := glue hc hp hw v
  refine ⟨p.join w,⟨gP.1,?_⟩,?_,fun d hd => (join_sites hc hp hw).1 d ?_⟩
  · have := gP.2.1
    cases J <;> simpa only [this,Windows.Offered] using op
  · rw [cost_at hu.1.2.1 hu.1.2.2] at hM
    rw [cP,cost_at hp.1.2.1 hp.1.2.2]
    linarith
  · rwa [← hp.1.2.1]

theorem exit_through (ht : t.Admissible) (hm : 0 ≤ m) (h0 : m ≤ t.rest)
    (h : Through t v J m i g M) :
    t.exit m i ≠ ⊥ ∧ ∀ p, BestExit t m i p → ∃ P, t.Runs none J P g ∧
      P.cost v - g ≤ M ∧ ∀ d ∈ Icc (before m) p.last, P.site d = p.site d := by
  have hc := cutting t.axis
  have h3 := ht.time.1
  obtain ⟨x₀,y,u,w,ho,hu,hw,hM⟩ := h
  have h1 := Windows.le_exit ht (by linarith) h0 hw
  refine ⟨fun e => absurd (le_bot_iff.mp (e ▸ h1)) WithBot.coe_ne_bot,fun p ⟨hp,ep⟩ => ?_⟩
  rw [ep] at h1
  have h2 : (w.reward:ℝ) ≤ p.reward := WithBot.coe_le_coe.mp h1
  obtain ⟨gP,cP⟩ := glue hc hu hp v
  refine ⟨u.join p,⟨gP.1,?_⟩,?_,fun d hd => (join_sites hc hu hp).2 d ?_⟩
  · have := gP.2.1
    cases J <;> simpa only [this,Windows.Offered] using ho
  · rw [cost_at hw.1.2.1 hw.1.2.2] at hM
    rw [cP,cost_at hp.1.2.1 hp.1.2.2]
    linarith
  · rwa [← hp.1.2.2]

/-- The path in Step 1 of the proof of P:tt-match, stopped at the site i of its middle. The pieces
and their costs are those of `comparison`, with the middle in two parts n₀ and n₁. -/
theorem compare_through {a₁ a₂ a₃ a₄ a₅ a₆ : Layer} {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℤ}
    {u r₁ r₂ n₀ n₁ r₃ r₄ w : History} {B k κ pk qk pl ql s₁ s₂ s₃ s₄ e ε : ℝ}
    (ho : Windows.Offered t J x₀ g)
    (h0 : Endpoints t.axis none (before (-t.cut.1)) a₁ x₀ x₁ u)
    (h1 : Endpoints t.axis none a₁ a₂ x₁ x₂ r₁) (h2 : Endpoints t.axis none a₂ a₃ x₂ x₃ r₂)
    (h3 : Endpoints t.axis none a₃ (before m) x₃ i n₀)
    (h3' : Endpoints t.axis none (before m) a₄ i x₄ n₁)
    (h4 : Endpoints t.axis none a₄ a₅ x₄ x₅ r₃) (h5 : Endpoints t.axis none a₅ a₆ x₅ x₆ r₄)
    (h6 : Endpoints t.axis none a₆ (before t.rest) x₆ x₇ w)
    (c0 : u.cost v - g ≤ k - κ + pk*B) (c1 : r₁.cost v ≤ (-s₁ + -pk + e)*B)
    (c2 : r₂.cost v ≤ (-s₂ + pl + e)*B) (c3 : n₀.cost v + n₁.cost v ≤ (-pl - ql + ε)*B)
    (c4 : r₃.cost v ≤ (-s₃ + ql + e)*B) (c5 : r₄.cost v ≤ (-s₄ + -qk + e)*B)
    (c6 : w.cost v ≤ κ + qk*B) :
    Through t v J m i g (k - (s₁+s₂+s₃+s₄)*B + (4*e+ε)*B) := by
  have hc := cutting t.axis
  obtain ⟨g1,e1⟩ := glue hc h0 h1 v
  obtain ⟨g2,e2⟩ := glue hc g1 h2 v
  obtain ⟨g3,e3⟩ := glue hc g2 h3 v
  obtain ⟨g5,e5⟩ := glue hc h5 h6 v
  obtain ⟨g4,e4⟩ := glue hc h4 g5 v
  obtain ⟨g6,e6⟩ := glue hc h3' g4 v
  refine ⟨x₀,_,_,_,ho,g3,g6,?_⟩
  rw [e3,e2,e1,e6,e4,e5]
  linarith

end TetrominoDeposition.Exchange.Match
