/-
Le Chen. A linear penalty on the output pays for the two spatial sums. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LastCone
public import TetrominoDeposition.Ages.TransferCone
public import TetrominoDeposition.Ages.ChainSplit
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

def cone (X : Diagram Ω) (u t m z c : ℝ) : Set Ω :=
  {ω | ∃ y : ℤ, z + c*|(y:ℝ)-m| < X.score 0 t u y ω - X.mean t u}

lemma cone_cut (h : LineInput.{v}) (hk : X.KernelInput) (hb : X.ScoreBounds a c C)
    (hu : |u| ≤ a) (hl : 0 < l) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hp : 0 ≤ p) (ht : 0 ≤ τ) (hz : 0 < z) (hc : 0 < β) (hβ : β ≤ l/4)
    {i : ℤ} (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ D/l → 3/4 ≤ X.law.real (X.success 0 τ u b x 0))
    (hf : X.LastTail u τ l ξ D A B) (m : ℝ) :
    X.law.real (X.cone u (p+τ) m (z+z+b) (2*β)) ≤
      2*B*(1+2*A*D/(β*(D/l)))*Real.exp (-(z/(2*A*D))) +
      8*(1/z+1/(β*(D/l)))*X.fluct (p+τ) u := by
  have hw := div_pos hD hl
  have h₁ := last_cone hf hl hD hA hB hp hz hc hw le_rfl m
  have h₂ := transfer_cone h hk hb hu hp ht hs hw hz hc (m+ξ)
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω
  rintro ⟨y,hy⟩
  obtain ⟨x,q,hq,he⟩ := score_cut (a := 0) hω.1 hω.2 le_rfl hp ht u y
  rw [zero_add] at hq
  rw [← he] at hy
  have hd : |(x:ℝ)-(m+ξ)| ≤ |(x:ℝ)-y-ξ|+|(y:ℝ)-m| := by
    rw [show (x:ℝ)-(m+ξ) = ((x:ℝ)-y-ξ)+((y:ℝ)-m) by ring]
    exact abs_add_le _ _
  by_cases he' : z+β*|(y:ℝ)-m| < q-τ*X.speed u+l/4*|(x:ℝ)-y-ξ|
  · exact .inl ⟨y,x,q,hq,he'⟩
  exact .inr ⟨x,by linarith only [hy,le_of_not_gt he',mul_le_mul_of_nonneg_left hd hc.le,
    mul_le_mul_of_nonneg_right hβ (abs_nonneg ((x:ℝ)-y-ξ))]⟩

end Diagram

end TetrominoDeposition.Ages
