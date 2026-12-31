/- Le Chen. A4. Old segments and two unconnected outer pieces.
The cuts can be on distinct faces of the same physical time. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Outer
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (gain)

variable {d : Data} {n : Counts} {A : Sources} {a b : Layer} {p q l u : History}
  {v K r : ℝ} {S : Scales} {z : Point}

def InBox (d : Data) (z : Point) (r W : ℝ) (a : Layer) (x : ℤ) : Prop :=
  (∃ t ∈ Icc z.1 (z.1+r), ∃ e, a = atLayer d t e) ∧ |(x:ℝ)-z.2| ≤ 4*W

lemma bridge (h : AtCentre S d n v K r z.1 z.2 A p)
    {i : ℤ} (ha : InBox d z r (S.W r) a i) :
    Connect n v (K*S.W r) (K*S.B r) z.2 (lo d z r) a (p.site (lo d z r)) i ∧
    Connect n v (K*S.W r) (K*S.B r) z.2 a (hi d z r) i (p.site (hi d z r)) := by
  obtain ⟨⟨t,ht,e,rfl⟩,hi⟩ := ha
  exact h.2.2.2 t ht e i hi

lemma top_three (hn : good n) (hl : path n (pre d.T) a l) (hp : path n a b p)
    (hu : path n b (post 0) u) {i : Fin A.size} (hs : l.start = A.site i)
    (he : l.finish = p.start) (he' : p.finish = u.start) (v : ℝ) :
    A.offer i + gain v l + gain v p + gain v u ≤ value n d v A := by
  obtain ⟨hx,hx',_⟩ := glue hl hp he
  have htop := top_bound (d := d) (A := A) hn (glue hx hu (hx'.trans he')).1 hs v
  rw [gain_join hx hu,gain_join hl hp] at htop
  linarith only [htop]

lemma pieces (hn : good n) (hr : 0 < r) (hz : Inside d r z)
    (h : AtCentre S d n v K r z.1 z.2 A p)
    (hl : path n (pre d.T) a l) (hu : path n b (post 0) u)
    (ha : InBox d z r (S.W r) a l.finish) (hb : InBox d z r (S.W r) b u.start)
    {i : Fin A.size} (hs : l.start = A.site i) :
    A.offer i + gain v l + gain v u ≤ value n d v A + 4*(K*S.B r) := by
  obtain ⟨hl',hl₀,hl₁,hu',hu₀,j,hj,ht⟩ := outer hr hz h
  obtain ⟨s,hs',hs₀,hs₁,hs₂,_⟩ := (bridge h ha).2
  obtain ⟨t,ht',ht₀,ht₁,ht₂,_⟩ := (bridge h hb).1
  have h₁ := top_three hn hl hs' hu' hs hs₀.symm (hs₁.trans hu₀.symm) v
  have h₂ := top_three (A := A) (i := j) hn hl' ht' hu
    (hl₀.trans hj) (hl₁.trans ht₀.symm) ht₁ v
  rw [gain_eq hs'] at h₁
  rw [gain_eq ht'] at h₂
  linarith only [h₁,h₂,hs₂,ht₂,ht]

lemma old_segment (hn : good n) (hr : 0 < r) (hz : Inside d r z)
    (h : AtCentre S d n v K r z.1 z.2 A p) (hq : path n a b q)
    (ha : InBox d z r (S.W r) a q.start) (hb : InBox d z r (S.W r) b q.finish) :
    gain v q ≤ 4*(K*S.B r) := by
  obtain ⟨hl,hl₀,hl₁,hu,hu₀,i,hi,ht⟩ := outer hr hz h
  obtain ⟨s,hs',hs₀,hs₁,hs₂,_⟩ := (bridge h ha).1
  obtain ⟨t,ht',ht₀,ht₁,ht₂,_⟩ := (bridge h hb).2
  obtain ⟨hx,hx',_⟩ := glue hl hs' (hl₁.trans hs₀.symm)
  have hy := (glue ht' hu (ht₁.trans hu₀.symm)).1
  have h₁ := top_three (A := A) (i := i) hn hx hq hy
    (hl₀.trans hi) (hx'.trans hs₁) ht₀.symm v
  rw [gain_join hl hs',gain_join ht' hu,gain_eq hs',gain_eq ht'] at h₁
  linarith only [h₁,hs₂,ht₂,ht]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
