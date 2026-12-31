/-
Le Chen. Two cuts compare independent copies of the short score. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutShortfall
public import TetrominoDeposition.Ages.ConeCut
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

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β s d ε Q : ℝ}

lemma cut_compare (h : LineInput.{v}) (hk : X.KernelInput) (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : z+z+b ≤ d*D)
    (h₁ : X.law.real {ω | X.score s t u 0 ω < X.mean t u - z} ≤ ε/3)
    (h₂ : X.law.real (X.cone u t (ξ*s) z (β*l)) ≤ ε/3)
    (h₃ : X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore t s u x 0 ω q ∧
      X.score t s u 0 ω + b < q + β*l*|(x:ℝ)-ξ*s|} ≤ ε/3) (w : ℝ) :
    X.law.real {ω | w+d*D < X.score 0 s u 0 ω} * X.law.real {ω | X.score 0 s u 0 ω ≤ w} ≤ ε := by
  obtain ⟨Z,hw,hz'⟩ := cut_copies h hk hs hst u
  rw [hz']
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h₁
    ((measureReal_union_le _ _).trans (add_le_add h₂ h₃))).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1,hw] with ω hω hwin
  rintro ⟨hlo,hhi⟩
  have ht := hs.trans hst
  obtain ⟨x,q,hq,he⟩ := score_cut (a := 0) hω.1 hω.2 le_rfl ht hs u 0
  rw [zero_add] at hq
  have hwin' : X.HasScore (0+s) t u (Z ω) 0 ω (X.score s t u 0 ω) := by rwa [zero_add]
  have hh := hwin'.prepend hω.1 hω.2 le_rfl hs ht
  rw [add_comm s t,← he] at hh
  rcases lt_or_ge (X.score s t u 0 ω) (X.mean t u-z) with h'|h'
  · exact .inl h'
  rcases lt_or_ge (z+β*l*|(x:ℝ)-ξ*s|) (X.score 0 t u x ω-X.mean t u) with hy|hy
  · exact .inr (.inl ⟨x,hy⟩)
  exact .inr (.inr ⟨x,q,hq,by linarith only [hlo,hhi,hh,h',hy,hz]⟩)

end Diagram

end TetrominoDeposition.Ages
