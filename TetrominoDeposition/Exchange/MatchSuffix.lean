/-
Le Chen. Witnesses with near sites at one layer have nearly the same cost from there on.
Book, Chapter 16, the normalized costs at zero.
-/
module

public import TetrominoDeposition.Exchange.MatchGap

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q : History} {a b : Layer} {c c' : ℝ}

/-- One direction: p has slack at most e, so continuing along q from b on saves at
most e and the loss of the connecting piece. -/
theorem suffix_le (hA : s.Admissible) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (q1 : q.On none a)
    (q2 : q.On none b) {e : ℝ} (he : s.best J - e ≤ c + p.reward)
    {v ρ W B T K g L δ η : ℝ} (hC : Connections s.axis none v ρ W B T K g L δ η)
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (h1 : Separated none ρ W T K g a b (p.site a) (q.site b))
    (h2 : Separated none ρ W T K g a b (q.site a) (q.site b))
    (hn : |(q.site a : ℝ) - p.site a| ≤ δ*W) :
    (p.restrict a p.last).cost v ≤ (q.restrict a q.last).cost v + e + η*B := by
  obtain ⟨r,hr,cr⟩ := connect hC hδ hw h2 h1 hn (cut_endpoints hc hq.1.1 q1 q2 hab)
  have h3 := runs_best hA (detour_runs hc hp hq p1 q2 hr)
  have h4 := detour_cost (p := p) (q := q) hr.1.2.1 hr.1.2.2 v
  have h5 := cost_split hc hp.1.1 p1 v
  have h6 := cut_cost hc hq.1.1 q1 q2 (on_last hq.1.1) hab q2.2.2 v
  have h7 : (detour p r q a b).duration = p.duration := by
    simp only [detour,History.duration,History.join,History.restrict,hq.1.2.2,hp.1.2.2]
  have h8 : (detour p r q a b).cost v = v*p.duration - (detour p r q a b).reward := by
    rw [History.cost,h7]
  have h9 : p.cost v = v*p.duration - p.reward := rfl
  linarith

/-- The costs from a on agree up to the slacks and the tolerance of test 1. -/
theorem suffix_near (hA : s.Admissible) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b) {e : ℝ}
    (he : s.best J - e ≤ c + p.reward) (he' : s.best J' - e ≤ c' + q.reward)
    {v ρ W B T K g L δ η : ℝ} (hC : Connections s.axis none v ρ W B T K g L δ η)
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (hS : ∀ i ∈ ({p.site a,q.site a} : Set ℤ), ∀ y ∈ ({p.site b,q.site b} : Set ℤ),
      Separated none ρ W T K g a b i y)
    (hn : |(p.site a : ℝ) - q.site a| ≤ δ*W) :
    |(p.restrict a p.last).cost v - (q.restrict a q.last).cost v| ≤ e + η*B := by
  have h1 := suffix_le hA hc hp hq hab p1 q1 q2 he hC hδ hw (hS _ (.inl rfl) _ (.inr rfl))
    (hS _ (.inr rfl) _ (.inr rfl)) (by rwa [abs_sub_comm])
  have h2 := suffix_le hA hc hq hp hab q1 p1 p2 he' hC hδ hw (hS _ (.inr rfl) _ (.inl rfl))
    (hS _ (.inl rfl) _ (.inl rfl)) hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Exchange.Match
