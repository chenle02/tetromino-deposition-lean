/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.LeftRate
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma below_closed (hv : ConvexOn ℝ univ v) {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed {x | leftRate v x ≤ f x} := by
  have hc : Continuous v := continuousOn_univ.mp (hv.continuousOn isOpen_univ)
  have he : {x | leftRate v x ≤ f x} =
      ⋂ y : ℝ, Iic y ∪ {x | v x-v y ≤ f x*(x-y)} := by
    ext x
    simp only [mem_ofPred_eq,left_below hv,mem_iInter,mem_union,mem_Iic]
    exact ⟨fun h y => or_iff_not_imp_left.mpr fun hn => h y (lt_of_not_ge hn),
      fun h y hy => (h y).resolve_left (not_le.mpr hy)⟩
  rw [he]
  exact isClosed_iInter fun y => isClosed_Iic.union
    (isClosed_le (hc.sub continuous_const) (hf.mul (continuous_id.sub continuous_const)))

lemma last_below (hv : ConvexOn ℝ univ v) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : a < B) (hl : leftRate v a ≤ f a)
    (hh : ∀ x ∈ Icc B (B+1), f x < leftRate v x) :
    ∃ x ∈ Ico a B, leftRate v x ≤ f x ∧
      ∀ h ∈ Ioc (0:ℝ) 1, f (x+h) < leftRate v (x+h) := by
  let S := Icc a (B+1) ∩ {x | leftRate v x ≤ f x}
  have hc : IsCompact S := isCompact_Icc.inter_right (below_closed hv hf)
  obtain ⟨x,hx⟩ := hc.exists_isGreatest ⟨a,⟨le_rfl,by linarith⟩,hl⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx.1
  have hB : x < B := lt_of_not_ge fun h => (hh x ⟨h,h₂⟩).not_ge h₃
  refine ⟨x,⟨h₁,hB⟩,h₃,?_⟩
  rintro h ⟨hp,hs⟩
  exact lt_of_not_ge fun hb => (show x < x+h by linarith).not_ge
    (hx.2 (show x+h ∈ S from ⟨⟨by linarith,by linarith⟩,hb⟩))

end Chord

end TetrominoDeposition.Cell
