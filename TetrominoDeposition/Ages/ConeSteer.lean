/-
Le Chen. Steering and tail bounds at the same deterministic duration. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ConeCut
public import TetrominoDeposition.Ages.LastHorizon
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β ε Q : ℝ}

lemma cone_bound (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hu : |u| ≤ a) (hl : 0 < l) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hz : 0 < z) (hc : 0 < β) (hβ : β/2 ≤ l/4)
    (ho : X.Steering K u p D (D/l))
    (hf : ∀ τ ∈ Icc 0 (K*(p+D)), ∃ b : ℝ, X.LastTail u τ l b D A B)
    (ht : K*(p+D) ≤ t) (hd : K*D ≤ z)
    (h₁ : 2*B*(1+2*A*D/((β/2)*(D/l)))*Real.exp (-(z/(2*A*D))) ≤ ε/2)
    (h₂ : 8*(1/z+1/((β/2)*(D/l)))*X.fluct t u ≤ ε/2) (m : ℝ) :
    X.law.real (X.cone u t m (3*z) β) ≤ ε := by
  obtain ⟨τ,hτ,i,_,hi⟩ := ho
  obtain ⟨b,hb⟩ := hf τ hτ
  have h' := cone_cut h hk hs hu hl hD hA hB (sub_nonneg.mpr (hτ.2.trans ht))
    hτ.1 hz (half_pos hc) hβ hi hb m
  rw [sub_add_cancel,mul_div_cancel₀ _ two_ne_zero] at h'
  refine le_trans ?_ (h'.trans ((add_le_add h₁ h₂).trans_eq (add_halves ε)))
  refine measureReal_mono ?_
  rintro ω ⟨y,hy⟩
  exact ⟨y,by linarith only [hd,hy]⟩

end Diagram

end TetrominoDeposition.Ages
