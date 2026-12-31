/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchGap.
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

variable {s : System} {J J' : Bool} {p q : History} {a b : Layer} {c c' : ℝ}

/-- Near starts give a connecting piece to the same end, at nearly the cost of a
given piece. -/
lemma connect {X : Cell.AxisZ} {v ρ W B T K g L δ η : ℝ} {i i' y : ℤ} {u : History}
    (hC : Swaps.Connections X none v ρ W B T K g L δ η) (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (h1 : Separated none ρ W T K g a b i y) (h2 : Separated none ρ W T K g a b i' y)
    (hi : |(i:ℝ) - i'| ≤ δ*W) (hu : Endpoints X none a b i y u) :
    ∃ t, Endpoints X none a b i' y t ∧ (cost v t) ≤ (cost v u) + η*B := by
  obtain ⟨⟨m,hm,_⟩,hcont⟩ := hC a b i y h1
  obtain ⟨⟨m',hm',_⟩,_⟩ := hC a b i' y h2
  have hd := hcont (.inl rfl) a b i' y h2 (.inl rfl) (by simpa using hδ) (by simpa using hδ)
    hi (by simpa using hw) m m' hm hm'
  obtain ⟨_,_,_,h⟩ := hm
  obtain ⟨t,ht,e',_⟩ := hm'
  refine ⟨t,ht,?_⟩
  have h3 := h u hu
  rw [e']
  linarith [(abs_le.mp hd).1]

/-- E:tt-separated. Paths of small slack that do not meet in a later interval of length
r/16 are more than δ W apart at the layer a. The tolerance η is that of test 1. -/
theorem separated (hA : (Able s)) (hc : Cutting s.axis) (hp : s.Runs none J p c)
    (hq : s.Runs none J' q c') (hab : a ≤ b) (p1 : p.On none a) (p2 : p.On none b)
    (q1 : q.On none a) (q2 : q.On none b) {e e' : ℝ}
    (he : (Windows.best s J) - e ≤ c + (pay p)) (he' : (Windows.best s J') - e' ≤ c' + (pay q))
    {v ρ W B T K g L δ η : ℝ} (hC : Swaps.Connections s.axis none v ρ W B T K g L δ η)
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (hS : ∀ i ∈ ({p.site a,q.site a} : Set ℤ), ∀ y ∈ ({p.site b,q.site b} : Set ℤ),
      Separated none ρ W T K g a b i y)
    {D₀ ξ ξ' w x z : ℝ} (hm : MeetsMany s ρ W B D₀ ξ ξ' w)
    (h0 : e ≤ ξ*B) (hs : e+e'+2*(η*B) ≤ ξ*B)
    (hK : ∀ u, s.Runs none J u c → u.site a = p.site a → (Windows.best s J) - ξ*B ≤ c + (pay u) →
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
  simp only [cost,d1] at ct
  simp only [cost,d2] at cr
  have hsum : e+e'+((pay (p.restrict a b))-(pay r))+((pay (q.restrict a b))-(pay t)) ≤ ξ*B := by
    linarith
  have hpath := detour_path hc hp.1.1 hq.1.1 p1 q2 hr
  have hsl := detour_slack hA hc hp hq hab p1 p2 q1 q2 hr ht he he'
    (ε := (pay (p.restrict a b))-(pay r)) (ε' := (pay (q.restrict a b))-(pay t))
    (by linarith) (by linarith)
  obtain ⟨d,hd',hm'⟩ := meet_after hA hc hp hq hab p1 p2 q1 q2 hr ht he he'
    (ε := (pay (p.restrict a b))-(pay r)) (ε' := (pay (q.restrict a b))-(pay t))
    (by linarith) (by linarith) hm h0 hsum
    (hK p hp rfl (by linarith))
    (hK _ (detour_runs hc hp hq p1 q2 hr) (hpath.2.1 a ⟨p1.2.1,le_rfl⟩) (by linarith))
    hx hz hxz hb
  exact hn d hd' hm'

end TetrominoDeposition.Sh.Upright.MatchPort
