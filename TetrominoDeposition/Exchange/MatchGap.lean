/-
Le Chen. Disjoint paths of small slack are separated, by the continuity of least costs in
test 1. Book, Chapter 16, E:tt-separated.
-/
module

public import TetrominoDeposition.Exchange.MatchApart

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q : History} {a b : Layer} {c c' : ℝ}

/-- Near starts give a connecting piece to the same end, at nearly the cost of a
given piece. -/
lemma connect {X : Cell.AxisZ} {v ρ W B T K g L δ η : ℝ} {i i' y : ℤ} {u : History}
    (hC : Connections X none v ρ W B T K g L δ η) (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (h1 : Separated none ρ W T K g a b i y) (h2 : Separated none ρ W T K g a b i' y)
    (hi : |(i:ℝ) - i'| ≤ δ*W) (hu : Endpoints X none a b i y u) :
    ∃ t, Endpoints X none a b i' y t ∧ t.cost v ≤ u.cost v + η*B := by
  obtain ⟨⟨m,hm,_⟩,hcont⟩ := hC a b i y h1
  obtain ⟨⟨m',hm',_⟩,_⟩ := hC a b i' y h2
  have hd := hcont (.inl rfl) a b i' y h2 (.inl rfl) (by simpa using hδ) (by simpa using hδ)
    hi (by simpa using hw) m m' hm hm'
  rcases hm with ⟨_,h⟩|⟨u₀,_,e,h⟩
  · exact absurd h WithTop.coe_ne_top
  rcases hm' with ⟨_,h'⟩|⟨t,ht,e',_⟩
  · exact absurd h' WithTop.coe_ne_top
  refine ⟨t,ht,?_⟩
  have h3 := h u hu
  rw [← WithTop.coe_injective e] at h3
  rw [← WithTop.coe_injective e']
  linarith [(abs_le.mp hd).1]

/-- E:tt-separated. Paths of small slack that do not meet in a later interval of length
r/16 are more than δ W apart at the layer a. The tolerance η is that of test 1. -/
theorem separated (hA : s.Admissible) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b) {e e' : ℝ}
    (he : s.best J - e ≤ c + p.reward) (he' : s.best J' - e' ≤ c' + q.reward)
    {v ρ W B T K g L δ η : ℝ} (hC : Connections s.axis none v ρ W B T K g L δ η)
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (hS : ∀ i ∈ ({p.site a,q.site a} : Set ℤ), ∀ y ∈ ({p.site b,q.site b} : Set ℤ),
      Separated none ρ W T K g a b i y)
    {D₀ ξ ξ' w x z : ℝ} (hm : s.MeetsMany ρ W B D₀ ξ ξ' w)
    (h0 : e ≤ ξ*B) (hs : e+e'+2*(η*B) ≤ ξ*B)
    (hK : ∀ u, s.Runs none J u c → u.site a = p.site a → s.best J - ξ*B ≤ c + u.reward →
      ∀ d, u.On none d → |time d| ≤ 8*ρ → |(u.site d : ℝ)| ≤ D₀*W)
    (hx : -(4*ρ) ≤ x) (hz : z ≤ 4*ρ) (hxz : ρ/16 ≤ z-x) (hb : time b ≤ x)
    (hn : ∀ d, time d ∈ Ioo x z → ¬ p.MeetsAt q none d) :
    δ*W < |(p.site a : ℝ) - q.site a| := by
  by_contra hlt
  rw [not_lt] at hlt
  have ep := cut_endpoints hc hp.1.1 p1 p2 hab
  have eq := cut_endpoints hc hq.1.1 q1 q2 hab
  obtain ⟨t,ht,ct⟩ := connect hC hδ hw (hS _ (.inl rfl) _ (.inl rfl))
    (hS _ (.inr rfl) _ (.inl rfl)) hlt ep
  obtain ⟨r,hr,cr⟩ := connect hC hδ hw (hS _ (.inr rfl) _ (.inr rfl))
    (hS _ (.inl rfl) _ (.inr rfl)) (by rwa [abs_sub_comm]) eq
  have hd {u u' : History} {i y i' y' : ℤ} (h : Endpoints s.axis none a b i y u)
      (h' : Endpoints s.axis none a b i' y' u') : u.duration = u'.duration := by
    simp only [History.duration,h.1.2.1,h.1.2.2,h'.1.2.1,h'.1.2.2]
  have d1 := hd ht ep
  have d2 := hd hr eq
  simp only [History.cost,d1] at ct
  simp only [History.cost,d2] at cr
  have hsum : e+e'+((p.restrict a b).reward-r.reward)+((q.restrict a b).reward-t.reward) ≤ ξ*B := by
    linarith
  have hpath := detour_path hc hp.1.1 hq.1.1 p1 q2 hr
  have hsl := detour_slack hA hc hp hq hab p1 p2 q1 q2 hr ht he he'
    (ε := (p.restrict a b).reward-r.reward) (ε' := (q.restrict a b).reward-t.reward)
    (by linarith) (by linarith)
  obtain ⟨d,hd',hm'⟩ := meet_after hA hc hp hq hab p1 p2 q1 q2 hr ht he he'
    (ε := (p.restrict a b).reward-r.reward) (ε' := (q.restrict a b).reward-t.reward)
    (by linarith) (by linarith) hm h0 hsum
    (hK p hp rfl (by linarith))
    (hK _ (detour_runs hc hp hq p1 q2 hr) (hpath.2.1 a ⟨p1.2.1,le_rfl⟩) (by linarith))
    hx hz hxz hb
  exact hn d hd' hm'

end TetrominoDeposition.Exchange.Match
