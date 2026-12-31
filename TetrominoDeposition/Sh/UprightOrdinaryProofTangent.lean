/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. All supporting slopes
attain the dual.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryTarget
public import TetrominoDeposition.Shells.Dual.Proof
public import TetrominoDeposition.Shells.Variables.SpeedRatioClosure
public import Mathlib.Analysis.Convex.Slope

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

open Dual

variable {S : Scales} {g : ℝ → ℝ} {p q l w : ℝ}

/-- A supporting line for a finite convex function on the whole line.
The slopes to the left are nonempty and bounded by each slope to the right. -/
lemma line_at {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (p : ℝ) :
    ∃ z : ℝ, ∀ t : ℝ, f p + z * (t-p) ≤ f t := by
  let L := {a : ℝ | ∃ x : ℝ, x < p ∧ (f p - f x)/(p-x) = a}
  have hn : L.Nonempty := ⟨_,p-1,by linarith,rfl⟩
  have upper (y : ℝ) (hy : p < y) : (f y - f p)/(y-p) ∈ upperBounds L := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hx hy
  refine ⟨sSup L,fun t => ?_⟩
  rcases lt_trichotomy t p with h | rfl | h
  · have hb : BddAbove L := ⟨_,upper (p+1) (by linarith)⟩
    have hs := (div_le_iff₀ (sub_pos.mpr h)).mp
      (le_csSup hb (show (f p - f t)/(p-t) ∈ L from ⟨t,h,rfl⟩))
    linarith
  · simp
  · have hs := (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le hn (upper t h))
    linarith

lemma supported_of_eq (hb : BddAbove (values g w)) (he : phi g w = p*w - kappa g p) :
    supports g w p := by
  refine ⟨hb,fun z hz => ?_⟩
  rw [he]
  linarith [value_le_phi hz p]

/-- Test a proposed support against a point in the full dual domain
where its own slope attains the supremum. This also handles an
unbounded dual outside that domain. -/
lemma support_eq (h : Standing S g) (hp : supports g w p) :
    phi g w = p*w - kappa g p := by
  obtain ⟨z,hz⟩ := line_at h.kappa_convex p
  have hm (t) : t*z - kappa g t ≤ p*z - kappa g p := by linarith [hz t]
  have he := hp.2 z (bddAbove_values hm)
  exact le_antisymm (by linarith [phi_le hm]) (value_le_phi hp.1 p)

lemma maximizes (h : Standing S g) (hc : cone g q l) (p : ℝ) :
    p*q - kappa g p ≤ l*q - kappa g l := by
  rw [← support_eq h hc.2.2]
  exact value_le_phi hc.2.2.1 p

end TetrominoDeposition.Sh.Upright.Ordinary
