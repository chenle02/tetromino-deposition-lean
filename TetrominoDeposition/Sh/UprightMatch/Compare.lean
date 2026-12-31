/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchCompare.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Wrong

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Exchange.System

variable {X Y : AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer} {x y z : ℤ}

/-- A path, possibly with the option, stays a path when the launches at its sites agree. -/
theorem persist (hp : p.Across X o a b)
    (he : ∀ t, a ≤ before t → after t ≤ b → ∀ e,
      Launch X t (p.site (before t),e) ↔ Launch Y t (p.site (before t),e)) :
    p.Across Y o a b := by
  obtain ⟨⟨hf,hl,ho,hs,hstep,hall⟩,rfl,rfl⟩ := hp
  refine ⟨⟨hf,hl,ho,hs,fun d hd => ?_,fun c d tag hc hd hr => ?_⟩,rfl,rfl⟩
  · obtain ⟨ha,hb,c,hc,hr⟩ := hstep d hd
    refine ⟨ha,hb,c,hc,?_⟩
    rcases hr with ⟨t,e,ht,rfl,hpost,htag⟩|hr
    · exact .inl ⟨t,e,(he t hc (hpost.symm.trans_le hb) e).mp ht,rfl,hpost,htag⟩
    · exact .inr hr
  · refine hall c d tag hc hd ?_
    rcases hr with ⟨t,e,ht,rfl,rfl,rfl⟩|hr
    · exact .inl ⟨t,e,(he t hc hd e).mpr ht,rfl,rfl,rfl⟩
    · exact .inr hr

lemma persist_ends (hp : Endpoints X o a b x y p)
    (he : ∀ t, a ≤ before t → after t ≤ b → ∀ e,
      Launch X t (p.site (before t),e) ↔ Launch Y t (p.site (before t),e)) :
    Endpoints Y o a b x y p := ⟨persist hp.1 he,hp.2⟩

/-- Two consecutive pieces are one path, with the sum of their costs. -/
theorem glue (hc : Cutting X) (hp : Endpoints X o a b x y p) (hq : Endpoints X o b c y z q)
    (v : ℝ) : Endpoints X o a c x z (p.join q) ∧ (cost v (p.join q)) = (cost v p) + (cost v q) :=
  ⟨join_endpoints hc hp hq,cost_join v (hp.1.2.2.trans hq.1.2.1.symm)⟩

/-- The least cost m_J of a class, offers included: the full time at the speed v less
the best value. -/
def classCost (s : System) (v : ℝ) (J : Bool) : ℝ := v*(s.rest+s.cut.1) - (Windows.best s J)

/-- An ordinary path of the class costs at least m_J. -/
theorem class_le {s : System} {J : Bool} {g : ℝ} (hA : (Able s))
    (hp : Endpoints s.axis none (before (-s.cut.1)) (before s.rest) x y p)
    (ho : Offered s J x g) (v : ℝ) : classCost s v J ≤ (cost v p) - g := by
  obtain ⟨k,hk,rfl⟩ := ho
  have h := runs_best (J := J) hA (runs_offer.mpr ⟨hp.1,k,by rw [hp.2.1]; exact hk,rfl⟩)
  have hd : p.duration = s.rest+s.cut.1 := by
    rw [History.duration,hp.1.2.1,hp.1.2.2]
    change s.rest - -s.cut.1 = _
    ring
  rw [classCost,cost,hd]
  linarith

/-- The comparison. The prefix and the suffix are those of the original k, normalized by
m and κ, the crossings are those of the four rows, and the middle is that of l. The
offsets of E:tt-offsets cancel, and the class costs at most m less the four savings. -/
theorem comparison {s : System} {J : Bool} (hA : (Able s)) (hc : Cutting s.axis)
    {a₁ a₂ a₃ a₄ a₅ a₆ : Layer} {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℤ} {u r₁ r₂ m₀ r₃ r₄ w : History}
    {g v B m κ pk qk pl ql s₁ s₂ s₃ s₄ e ε : ℝ}
    (h0 : Endpoints s.axis none (before (-s.cut.1)) a₁ x₀ x₁ u) (ho : Offered s J x₀ g)
    (h1 : Endpoints s.axis none a₁ a₂ x₁ x₂ r₁) (h2 : Endpoints s.axis none a₂ a₃ x₂ x₃ r₂)
    (h3 : Endpoints s.axis none a₃ a₄ x₃ x₄ m₀) (h4 : Endpoints s.axis none a₄ a₅ x₄ x₅ r₃)
    (h5 : Endpoints s.axis none a₅ a₆ x₅ x₆ r₄)
    (h6 : Endpoints s.axis none a₆ (before s.rest) x₆ x₇ w)
    (c0 : (cost v u) - g ≤ m - κ + pk*B) (c1 : (cost v r₁) ≤ (-s₁ + -pk + e)*B)
    (c2 : (cost v r₂) ≤ (-s₂ + pl + e)*B) (c3 : (cost v m₀) ≤ (-pl - ql + ε)*B)
    (c4 : (cost v r₃) ≤ (-s₃ + ql + e)*B) (c5 : (cost v r₄) ≤ (-s₄ + -qk + e)*B)
    (c6 : (cost v w) ≤ κ + qk*B) :
    classCost s v J ≤ m - (s₁+s₂+s₃+s₄)*B + (4*e+ε)*B := by
  obtain ⟨g5,e5⟩ := glue hc h5 h6 v
  obtain ⟨g4,e4⟩ := glue hc h4 g5 v
  obtain ⟨g3,e3⟩ := glue hc h3 g4 v
  obtain ⟨g2,e2⟩ := glue hc h2 g3 v
  obtain ⟨g1,e1⟩ := glue hc h1 g2 v
  obtain ⟨g0,e0⟩ := glue hc h0 g1 v
  have h := class_le hA g0 ho v
  rw [e0,e1,e2,e3,e4,e5] at h
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
