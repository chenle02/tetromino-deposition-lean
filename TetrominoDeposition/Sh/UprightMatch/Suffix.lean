/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchSuffix.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Gap

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q : History} {a b : Layer} {c c' : ℝ}

/-- One direction: p has slack at most e, so continuing along q from b on saves at
most e and the loss of the connecting piece. -/
theorem suffix_le (hA : (Able s)) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (q1 : q.On none a)
    (q2 : q.On none b) {e : ℝ} (he : (Windows.best s J) - e ≤ c + (pay p))
    {v ρ W B T K g L δ η : ℝ} (hC : Swaps.Connections s.axis none v ρ W B T K g L δ η)
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (h1 : Separated none ρ W T K g a b (p.site a) (q.site b))
    (h2 : Separated none ρ W T K g a b (q.site a) (q.site b))
    (hn : |(q.site a : ℝ) - p.site a| ≤ δ*W) :
    (cost v (p.restrict a p.last)) ≤ (cost v (q.restrict a q.last)) + e + η*B := by
  obtain ⟨r,hr,cr⟩ := connect hC hδ hw h2 h1 hn (cut_endpoints hc hq.1.1 q1 q2 hab)
  have h3 := runs_best hA (detour_runs hc hp hq p1 q2 hr)
  have h4 := detour_cost (p := p) (q := q) hr.1.2.1 hr.1.2.2 v
  have h5 := cost_split hc hp.1.1 p1 v
  have h6 := cut_cost hc hq.1.1 q1 q2 (on_last hq.1.1) hab q2.2.2 v
  have h7 : (detour p r q a b).duration = p.duration := by
    simp only [detour,History.duration,History.join,History.restrict,hq.1.2.2,hp.1.2.2]
  have h8 : (cost v (detour p r q a b)) = v*p.duration - (pay (detour p r q a b)) := by
    rw [cost,h7]
  have h9 : (cost v p) = v*p.duration - (pay p) := rfl
  linarith

/-- The costs from a on agree up to the slacks and the tolerance of test 1. -/
theorem suffix_near (hA : (Able s)) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b) {e : ℝ}
    (he : (Windows.best s J) - e ≤ c + (pay p)) (he' : (Windows.best s J') - e ≤ c' + (pay q))
    {v ρ W B T K g L δ η : ℝ} (hC : Swaps.Connections s.axis none v ρ W B T K g L δ η)
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (hS : ∀ i ∈ ({p.site a,q.site a} : Set ℤ), ∀ y ∈ ({p.site b,q.site b} : Set ℤ),
      Separated none ρ W T K g a b i y)
    (hn : |(p.site a : ℝ) - q.site a| ≤ δ*W) :
    |(cost v (p.restrict a p.last)) - (cost v (q.restrict a q.last))| ≤ e + η*B := by
  have h1 := suffix_le hA hc hp hq hab p1 q1 q2 he hC hδ hw (hS _ (.inl rfl) _ (.inr rfl))
    (hS _ (.inr rfl) _ (.inr rfl)) (by rwa [abs_sub_comm])
  have h2 := suffix_le hA hc hq hp hab q1 p1 p2 he' hC hδ hw (hS _ (.inr rfl) _ (.inl rfl))
    (hS _ (.inl rfl) _ (.inl rfl)) hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Sh.Upright.MatchPort
