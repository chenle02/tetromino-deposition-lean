/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.SupportShift
public import TetrominoDeposition.Cell.EdgeAllowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma allowed_closed (v : ℝ → ℝ) (a s w e : ℝ) : IsClosed (allowed v a s w e) := by
  have he : allowed v a s w e =
      ⋂ x ∈ Icc (-a) a, {X | (x-w)*X ≤ s*(v x-v w)+e} := by
    ext
    simp only [allowed,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.mul continuous_id) continuous_const

lemma allowed_compact (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    IsCompact (allowed v a s w e) := by
  let D := leftRate v a*s + e/edgeDist a w
  exact (isCompact_Icc (a:=-D) (b:=D)).of_isClosed_subset (allowed_closed _ _ _ _ _) fun _ hx =>
    abs_le.mp (displacement_bound hv hf hw hs he hx)

lemma allowed_endpoints (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    let S := allowed v a s w e
    IsLeast S (sInf S) ∧ IsGreatest S (sSup S) := by
  intro S
  have hc := allowed_compact hv hf hw hs he
  have hn : S.Nonempty := ⟨_,support_inside hv hs he a w⟩
  exact ⟨hc.isLeast_sInf hn,hc.isGreatest_sSup hn⟩

lemma allowed_interval (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    let S := allowed v a s w e
    S = Icc (sInf S) (sSup S) := by
  intro S
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hf hw hs he
  ext X
  refine ⟨fun h => ⟨hl.2 h,hr.2 h⟩,?_⟩
  rintro ⟨h₁,h₂⟩ x hx
  rcases le_total 0 (x-w) with h|h
  · exact (mul_le_mul_of_nonneg_left h₂ h).trans (hr.1 x hx)
  exact (mul_le_mul_of_nonpos_left h₁ h).trans (hl.1 x hx)

end Chord

end TetrominoDeposition.Cell
