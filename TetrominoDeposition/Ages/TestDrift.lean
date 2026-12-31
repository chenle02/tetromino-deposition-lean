/-
Le Chen. A common deterministic drift for the two nearby scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.OneSite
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

variable {a c C u l r H η δ : ℝ}

theorem test_drift (h : LineInput.{v}) (hk : X.KernelInput) (hq : X.Quantiles a)
    (hb : X.ScoreBounds a c C) (ht : X.TestAt η u r l H)
    (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hr : 0 < r) (hH : 0 < H)
    (hδ : δ ∈ Ioo 0 1) (hd : 9*δ < 1) (hη : η < δ^4) :
    ∃ ξ : ℝ, (u = 0 → ξ = 0) ∧
      X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ) ∧
      X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ) := by
  have hj (w : ℝ) (hw : |w| ≤ a+1) (p q : ℝ) (hp : 0 ≤ p) (hq' : 0 ≤ q)
      (_ : p+q ≤ r) := centreQuant_join h hk hq hδ u hw hp hq'
  have hd' : 1-4*δ ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith only [hd,hδ.1]
  have hs := X.centreQuant_sum_bound hk hq hb ht hu hl hH hδ hd hη hj
  obtain ⟨h0,hξ⟩ := X.typical_drift hk hq hb ht hu hl hr hH hδ hd hη hj
    (fun _ hw _ _ hp hq' _ => centreQuant_join h hk hq hd' u hw hp hq')
  let ξ := (X.centreQuant u r (u+l) δ - X.centreQuant u r (u-l) δ) / (2*l*r)
  refine ⟨ξ,fun e => h0 (by rw [e]; exact X.centreQuant_reflect h r l δ),?_,?_⟩
  · intro p hp
    refine typical_translate h
      (X.typical_score hk hq hb ht hu hl hp hH hδ (Or.inl rfl) (hs p hp)) ?_
    rw [add_sub_cancel_left]
    exact (hξ p hp).1
  intro p hp
  refine typical_translate h
    (X.typical_score hk hq hb ht hu hl hp hH hδ (Or.inr rfl) (hs p hp)) ?_
  rw [show X.speed u - l*ξ - X.speed u = -(l*ξ) by ring,neg_mul,sub_neg_eq_add]
  exact (hξ p hp).2

end Diagram

end TetrominoDeposition.Ages
