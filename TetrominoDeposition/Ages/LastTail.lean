/-
Le Chen. A full interval with a deterministic displacement penalty. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FullStretch
public import TetrominoDeposition.Ages.SearchFull
public import TetrominoDeposition.Ages.SpreadFull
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

variable {u r l ξ D p k K A B z : ℝ}

def LastTail (X : Diagram Ω) (u p l b D A B : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ z : ℝ, 0 ≤ z → ∀ F : Finset ℤ,
    (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ D/l) →
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore a p u x y ω q ∧
      z*(A*D) < q - p*X.speed u + l/4 * |(x:ℝ)-y-b|} ≤ B*Real.exp (-z/2)

lemma LastTail.weaken {A' B' : ℝ} (h : X.LastTail u p l ξ D A B)
    (hd : 0 ≤ D) (hA : A ≤ A') (hB : B ≤ B') : X.LastTail u p l ξ D A' B' := by
  intro a ha z hz F hF
  refine (measureReal_mono ?_).trans ((h a ha z hz F hF).trans
    (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le))
  rintro ω ⟨y,hy,x,q,hq,ht⟩
  exact ⟨y,hy,x,q,hq,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hd) hz) ht⟩

lemma FullTail.last (ht : X.FullTail u p l ξ (A*D) (X.speed u))
    (hl : 0 < l) (hD : 0 < D) (hA : 1 ≤ A) :
    X.LastTail u p l (ξ*p) D A (Real.exp 6) := by
  intro a ha z hz F hF
  have hF' := fun i hi j hj => (hF i hi j hj).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hD.le hA) hl.le)
  refine (measureReal_mono ?_).trans ((ht a ha z F hF').trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hz])) (Real.exp_pos _).le))
  rintro ω ⟨y,hy,x,q,hq,ht'⟩
  exact ⟨y,hy,x,q,hq,ht'.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [hl]) (abs_nonneg _)))⟩

end Diagram

end TetrominoDeposition.Ages
