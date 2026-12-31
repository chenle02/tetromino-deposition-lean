/-
Le Chen. Small deviations on intervals at the horizon width. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ConeCut
public import TetrominoDeposition.Ages.WideRiseLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β ε Q : ℝ}

lemma cone_box (hl : 0 < l) (hD : 0 < D) (hb : 0 < β)
    (hp : ∀ m : ℝ, X.law.real (X.cone u r m (ε*D) (β*l)) ≤ ε)
    (hc : 0 ≤ ε) (hz : ε+β*Q ≤ z) (F : Finset ℤ)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ Q*(D/l)) :
    X.law.real {ω | ∃ y ∈ F, z*D < X.score 0 r u y ω - X.mean r u} ≤ ε := by
  rcases F.eq_empty_or_nonempty with h|⟨m,hm⟩
  · simpa [h] using hc
  refine (measureReal_mono ?_).trans (hp m)
  rintro ω ⟨y,hy,he⟩
  have hq : |(y:ℝ)-m| ≤ Q*(D/l) := abs_sub_le_iff.mpr ⟨hF _ hy _ hm,hF _ hm _ hy⟩
  refine ⟨y,lt_of_le_of_lt ?_ he⟩
  have he' : β*l*(Q*(D/l)) = β*Q*D := by field_simp
  linarith only [mul_le_mul_of_nonneg_right hz hD.le,
    mul_le_mul_of_nonneg_left hq (mul_pos hb hl).le,he']

lemma cone_rise (hl : 0 < l) (hD : 0 < D) (hb : 0 < β)
    (hp : X.law.real (X.cone u r 0 (ε*D) (β*l)) ≤ ε)
    (hm : X.mean r u ≤ r*X.speed u) (hz : ε+β ≤ z) (hz' : 0 < z) :
    X.law.real {ω | z*D < X.rise u r (D/l) ω} ≤ ε := by
  refine (measureReal_mono ?_).trans hp
  intro ω hω
  obtain ⟨y,hy,he⟩ := X.rise_winner u r (div_pos hD hl).le ω
  rw [mem_ofPred_eq,he,lt_max_iff] at hω
  have hf := hω.resolve_right (not_lt.mpr (mul_pos hz' hD).le)
  refine ⟨y,?_⟩
  rw [sub_zero]
  linarith only [hf,hm,mul_le_mul_of_nonneg_right hz hD.le,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mp hy) hb.le]

end Diagram

end TetrominoDeposition.Ages
