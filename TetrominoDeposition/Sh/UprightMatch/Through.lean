/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchThrough.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Fill
public import TetrominoDeposition.Sh.UprightMatch.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables CuttingPlanarity

variable {t : System} {J : Bool} {g v M : ℝ} {i x₀ : ℤ} {m : Layer}

/-- A path of the class J with offer g through the site i of the layer m, in two parts, whose
normalized cost is at most M. -/
def Through (t : System) (v : ℝ) (J : Bool) (m : Layer) (i : ℤ) (g M : ℝ) : Prop :=
  ∃ x₀ y u w, Exchange.Windows.Offered t J x₀ g ∧
    Endpoints t.axis none (before (-t.cut.1)) m x₀ i u ∧
    Endpoints t.axis none m (before t.rest) i y w ∧ (cost v u) - g + (cost v w) ≤ M

theorem entry_through (ht : Able t) (hm : Inside t m) (h : Through t v J m i g M) :
    arrival t m J i ≠ ⊥ ∧ ∀ c p, BestEntry t m J i c p → ∃ P, t.Runs none J P c ∧
      cost v P - c ≤ M ∧ ∀ d ∈ Icc p.first m, P.site d = p.site d := by
  have hc := cutting t.axis
  obtain ⟨x₀,y,u,w,ho,hu,hw,hM⟩ := h
  have h1 := le_arrival ht hm ho hu
  refine ⟨fun e => absurd (le_bot_iff.mp (e ▸ h1)) WithBot.coe_ne_bot,fun c p ⟨op,hp,ep⟩ => ?_⟩
  rw [ep] at h1
  have h2 : g + pay u ≤ c + pay p := WithBot.coe_le_coe.mp h1
  obtain ⟨gP,cP⟩ := glue hc hp hw v
  refine ⟨p.join w,⟨gP.1,?_⟩,?_,fun d hd => (join_sites hc hp hw).1 d ?_⟩
  · have := gP.2.1
    cases J <;> simpa only [this,Exchange.Windows.Offered] using op
  · rw [cost_ends hu.1.2.1 hu.1.2.2] at hM
    rw [cP,cost_ends hp.1.2.1 hp.1.2.2]
    linarith
  · rwa [← hp.1.2.1]

theorem exit_through (ht : Able t) (hm : Inside t m) (h : Through t v J m i g M) :
    exit t m i ≠ ⊥ ∧ ∀ p, BestExit t m i p → ∃ P, t.Runs none J P g ∧
      cost v P - g ≤ M ∧ ∀ d ∈ Icc m p.last, P.site d = p.site d := by
  have hc := cutting t.axis
  obtain ⟨x₀,y,u,w,ho,hu,hw,hM⟩ := h
  have h1 := le_exit ht hm hw
  refine ⟨fun e => absurd (le_bot_iff.mp (e ▸ h1)) WithBot.coe_ne_bot,fun p ⟨hp,ep⟩ => ?_⟩
  rw [ep] at h1
  have h2 : pay w ≤ pay p := WithBot.coe_le_coe.mp h1
  obtain ⟨gP,cP⟩ := glue hc hu hp v
  refine ⟨u.join p,⟨gP.1,?_⟩,?_,fun d hd => (join_sites hc hu hp).2 d ?_⟩
  · have := gP.2.1
    cases J <;> simpa only [this,Exchange.Windows.Offered] using ho
  · rw [cost_ends hw.1.2.1 hw.1.2.2] at hM
    rw [cP,cost_ends hp.1.2.1 hp.1.2.2]
    linarith
  · rwa [← hp.1.2.2]

/-- The path in Step 1 of the proof of P:tt-match, stopped at the site i of its middle. The pieces
and their costs are those of `comparison`, with the middle in two parts n₀ and n₁. -/
theorem compare_through {a₁ a₂ a₃ a₄ a₅ a₆ : Layer} {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℤ}
    {u r₁ r₂ n₀ n₁ r₃ r₄ w : History} {B k κ pk qk pl ql s₁ s₂ s₃ s₄ e ε : ℝ}
    (ho : Exchange.Windows.Offered t J x₀ g)
    (h0 : Endpoints t.axis none (before (-t.cut.1)) a₁ x₀ x₁ u)
    (h1 : Endpoints t.axis none a₁ a₂ x₁ x₂ r₁) (h2 : Endpoints t.axis none a₂ a₃ x₂ x₃ r₂)
    (h3 : Endpoints t.axis none a₃ m x₃ i n₀)
    (h3' : Endpoints t.axis none m a₄ i x₄ n₁)
    (h4 : Endpoints t.axis none a₄ a₅ x₄ x₅ r₃) (h5 : Endpoints t.axis none a₅ a₆ x₅ x₆ r₄)
    (h6 : Endpoints t.axis none a₆ (before t.rest) x₆ x₇ w)
    (c0 : (cost v u) - g ≤ k - κ + pk*B) (c1 : (cost v r₁) ≤ (-s₁ + -pk + e)*B)
    (c2 : (cost v r₂) ≤ (-s₂ + pl + e)*B) (c3 : (cost v n₀) + (cost v n₁) ≤ (-pl - ql + ε)*B)
    (c4 : (cost v r₃) ≤ (-s₃ + ql + e)*B) (c5 : (cost v r₄) ≤ (-s₄ + -qk + e)*B)
    (c6 : (cost v w) ≤ κ + qk*B) :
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

end TetrominoDeposition.Sh.Upright.MatchPort
