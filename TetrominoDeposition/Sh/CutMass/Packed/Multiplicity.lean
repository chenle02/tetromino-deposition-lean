/- Le Chen. A4. The two faces testing disjointness give a
deterministic bound on the number of successful centres in one field.
Compare Shells/Count/PackNear.lean for the one-cell case. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Grid
public import TetrominoDeposition.Sh.Anchor.Base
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

variable {d : Data} {n : Counts} {r W K H : ℝ} {a z : Point}
  {S : Scales} {F J : Finset Point}

def Separate (d : Data) (t : ℝ) (p q : History) : Prop :=
  ∀ c, c ≤ atLayer d t false → ¬p.MeetsAt q none c

def Visit (d : Data) (r W : ℝ) (z : Point) (p : History) : Prop :=
  ∃ t ∈ Icc z.1 (z.1+r), ∃ e, |(p.site (atLayer d t e) : ℝ) - z.2| ≤ 4*W

def Narrow (d : Data) (r W K : ℝ) (z : Point) (p : History) : Prop :=
  ∀ t ∈ Icc (z.1-8*r) (z.1+8*r), ∀ e, |(p.site (atLayer d t e) : ℝ) - z.2| ≤ K*W

/-- It suffices to retain the first confinement and visits by the first
list. The early and late tests still require both near winners. -/
def After (d : Data) (n : Counts) (r W K H : ℝ) (z : Point) : Prop :=
  (∃ p q, d.nearWinner n d.A H p ∧ d.nearWinner n d.right H q ∧
    Separate d (z.1-2*r) p q ∧ Narrow d r W K z p) ∧
  (∀ p q, d.nearWinner n d.A H p → d.nearWinner n d.right H q → ¬Separate d (z.1+r) p q) ∧
  ∀ p, d.nearWinner n d.A H p → Visit d r W z p

lemma age_mono (d : Data) : Monotone fun t : ℝ => atLayer d t false := by
  intro s t hst
  exact (span_pre (tsub_le_tsub_left (Real.toNNReal_mono hst) d.T)).2.2.1

lemma lag (ha : After d n r W K H a) (hz : After d n r W K H z) : z.1-a.1 ≤ 3*r := by
  obtain ⟨p,q,hp,hq,he,_⟩ := hz.1
  by_contra! h
  have ht : a.1+r ≤ z.1-2*r := by linarith
  exact ha.2.1 p q hp hq (fun c hc => he c (hc.trans (age_mono d ht)))

lemma close (hr : 0 < r) (ha : After d n r W K H a) (hz : After d n r W K H z) :
    Nearby r W K a z := by
  have hl := lag ha hz
  have hu := lag hz ha
  refine ⟨abs_sub_le_iff.mpr ⟨hl,hu⟩,?_⟩
  obtain ⟨p,_,hp,_,_,hw⟩ := ha.1
  obtain ⟨t,⟨ht,ht'⟩,e,he⟩ := hz.2.2 p hp
  have hi : t ∈ Icc (a.1-8*r) (a.1+8*r) := ⟨by linarith,by linarith⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hw t hi e)
  obtain ⟨h₃,h₄⟩ := abs_le.mp he
  rw [abs_le]
  constructor <;> linarith

lemma multiplicity (hr : 0 < r) (hW : 0 < S.W r) (hF : Spaced S r F)
    (hJ : J ⊆ F) (h : ∀ z ∈ J, After d n r (S.W r) K H z) :
    J.card ≤ capacity K := by
  rcases J.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact Nat.zero_le _
  exact packed (a := a) hr hW hF hJ fun z hz => close hr (h a ha) (h z hz)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
