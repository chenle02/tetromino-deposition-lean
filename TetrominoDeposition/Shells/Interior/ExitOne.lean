/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitConfined

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d C u ε T l y a b : ℝ}
  {k : ℕ} {X : AxisZ}

lemma exit_one (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : ExitReady S F D d C u ε T l k) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hc : CostComparison S (v 0) F ε C k a T y u X)
    (ha : a ≤ b) (hb : b+l ≤ a+T) (hX : Cutting X)
    (h₁ : ∀ z, ¬ Launch X b z) (h₂ : ∀ z, ¬ Launch X (b+l) z) :
    ExitPiece b l y (D*S.W T) ((D-d)*S.W T) X := by
  intro q hq hi hj
  by_cases hconf : q.Confined none (siteWindow y (D*S.W T))
  · exact ⟨q,⟨hq,hconf⟩,rfl,rfl,le_rfl⟩
  obtain ⟨p,hp,hx,hy,he⟩ := exit_upper h hr hu hC hk hc ha hb hi hj
  have hp' := exit_confined h hf hr hu hC hk hc ha hb hX h₁ h₂ hp
    (hx.symm ▸ hi) (hy.symm ▸ hj) (by rw [hx,hy]; exact he)
  refine ⟨p,⟨hp,hp'⟩,hx,hy,?_⟩
  have hlt := lt_of_not_ge (fun hq' => hconf
    (exit_confined h hf hr hu hC hk hc ha hb hX h₁ h₂ hq hi hj hq'))
  have hh := he.trans hlt.le
  simp only [History.cost,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2,
    sub_le_sub_iff_left,Int.cast_le] at hh
  exact hh

lemma exit_tail {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ u : ℝ, 1 ≤ u ∧ C * Real.exp (-u) ≤ δ := by
  refine ⟨1+C/δ, le_add_of_nonneg_right (div_nonneg (zero_le_one.trans hC) hδ.le), ?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← div_le_iff₀' hδ]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

end TetrominoDeposition.Shells.Interior
