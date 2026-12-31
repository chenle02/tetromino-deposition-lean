/-
Le Chen. Keep the middle time strictly between the two exterior bands. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandCells
public import TetrominoDeposition.Shells.Interior.CylSlice
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

/-- Left and right observation bands [u,U], [v,V] and the middle
interval [s,s+l], all in the common interval [a,a+t]. -/
structure MiddleCuts (a t u U v V s l : ℝ) : Prop where
  start : a < u
  first : u < U
  gap : U < s
  pre : s < a+t/2
  post : a+t/2 < s+l
  gap' : s+l < v
  last : v < V
  stop : V < a+t

variable {a t u U v V s l : ℝ} {c e : Layer} {X : AxisZ} {p : History}

lemma middle_cuts (a : ℝ) (ht : 0 < t) :
    MiddleCuts a t (a+t/8) (a+t/8+t/8) (a+3*t/4) (a+3*t/4+t/8) (a+t/3) (t/3) := by
  constructor <;> linarith

namespace MiddleCuts

variable (h : MiddleCuts a t u U v V s l)
include h

lemma early : Wing a s u U id (fun _ => before s) :=
  ⟨h.first,h.start.le,h.gap.le,fun _ hc =>
    ⟨h.start.le.trans (time_mono hc.2.1),le_rfl⟩⟩

lemma late : Wing (s+l) (a+t) v V (fun _ => after (s+l)) id :=
  ⟨h.last,h.gap'.le,h.stop.le,fun _ he =>
    ⟨le_rfl,(time_mono he.2.2).trans h.stop.le⟩⟩

lemma middle_on :
    middle a t ∈ Icc (before s) (after (s+l)) :=
  ⟨Selected.before_mono h.pre.le,Prod.Lex.le_iff.mpr (.inl h.post)⟩

lemma inside (hc : ProbeIn u U c) (he : ProbeIn v V e) :
    c ≤ before s ∧ before s ≤ after (s+l) ∧ after (s+l) ≤ e :=
  ⟨hc.2.2.trans (Prod.Lex.le_iff.mpr (.inl h.gap)),
    h.middle_on.1.trans h.middle_on.2,
    (show after (s+l) ≤ before v from Prod.Lex.le_iff.mpr (.inl h.gap')).trans he.2.1⟩

lemma within (hp : slab a t X p) (hc : ProbeIn u U c) (he : ProbeIn v V e) :
    p.Within c e := by
  obtain ⟨h₁,h₂,h₃⟩ := h.inside hc he
  exact ⟨hp.2.1.trans_le ((Selected.before_mono h.start.le).trans hc.2.1),
    h₁.trans (h₂.trans h₃),(he.2.2.trans (Selected.after_mono h.stop.le)).trans_eq hp.2.2.symm⟩

lemma sliced : Slice a t s l :=
  ⟨(h.start.trans (h.first.trans h.gap)).le,by linarith only [h.pre,h.post],
    (h.gap'.trans (h.last.trans h.stop)).le⟩

end MiddleCuts

end TetrominoDeposition.Shells.Interior
