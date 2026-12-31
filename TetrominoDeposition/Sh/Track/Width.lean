/-
Le Chen. P:sh-chord A2, Chapter 20, first tracking phase. The two endpoints of the slope
interval give separate bounds on displacement. Uses the tests and the support translation from
Cell.
-/
module

public import TetrominoDeposition.Sh.TrackTarget
public import TetrominoDeposition.Cell.FreshTrackingClosure
public import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Track

open Graphical Cell Cell.Chord

variable {v : ℝ → ℝ} {a w y s l h e E : ℝ}

lemma convex (hv : ConvexOn ℝ univ v) (m : ℝ) : ConvexOn ℝ univ (centred v m) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ p q hp hq hpq
  have hv' := hv.2 (mem_univ (m+x)) (mem_univ (m+y)) hp hq hpq
  simp only [smul_eq_mul,centred] at hv' ⊢
  rw [show m+(p*x+q*y) = p*(m+x)+q*(m+y) by
    linarith only [congrArg (fun z => m*z) hpq]]
  exact hv'

/-- An interior tilt has two finite extremal displacements, without symmetry. -/
lemma endpoints (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    let S := allowed v a s w e
    IsLeast S (sInf S) ∧ IsGreatest S (sSup S) := by
  intro S
  have ha := (abs_nonneg w).trans_lt hw
  obtain ⟨hw₁,hw₂⟩ := abs_lt.mp hw
  let L := -(s*(v (-a)-v w)+e)/(a+w)
  let U := (s*(v a-v w)+e)/(a-w)
  have hb : S ⊆ Icc L U := by
    intro X hX
    constructor
    · apply (div_le_iff₀ (by linarith : 0 < a+w)).mpr
      linarith only [hX (-a) ⟨le_rfl,by linarith⟩]
    · apply (le_div_iff₀ (by linarith : 0 < a-w)).mpr
      linarith only [hX a ⟨by linarith,le_rfl⟩]
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset (allowed_closed _ _ _ _ _) hb
  have hn : S.Nonempty := ⟨_,support_inside hv hs he a w⟩
  exact ⟨hc.isLeast_sInf hn,hc.isGreatest_sSup hn⟩

/-- Move both endpoints by the same amount and rescale by F. The common
translation cancels from their difference. -/
lemma cost_width (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hy : |y| < a)
    (hl : 0 < l) (hs : l ≤ s) (hh : 0 < h) (he : 0 < e) (hE : 0 ≤ E)
    (hi : allowed v a l y h ⊆ allowed v a l w (513*(E+e))) :
    width v a (share*l) y (share*h) ≤ 513*(1+E/e)*width v a s w e := by
  let F := 513*(1+E/e)
  have hF : 1 ≤ F := by unfold F; linarith [div_nonneg hE he.le]
  have hf := zero_lt_one.trans_le hF
  have heq : F*e = 513*(E+e) := by unfold F; field_simp; ring
  have ht : l ≤ F*s := hs.trans (le_mul_of_one_le_left (hl.trans_le hs).le hF)
  let r := (l-share*l)*leftRate v y + (F*s-l)*leftRate v w
  have shift (X : ℝ) (hx : X ∈ allowed v a (share*l) y (share*h)) :
      F⁻¹*(X+r) ∈ allowed v a s w e := by
    have h₁ := hi (longer_support hv (mul_le_of_le_one_left hl.le share_lt.le)
      (mul_le_of_le_one_left hh.le share_lt.le) hx)
    have h₂ := longer_support hv ht heq.symm.le h₁
    have h₃ := scaled_allowed (inv_pos.mpr hf) h₂
    simpa only [inv_mul_cancel_left₀ hf.ne',r,add_assoc] using h₃
  obtain ⟨h₁,h₂⟩ := endpoints hv hy (mul_pos share_pos hl) (mul_pos share_pos hh)
  obtain ⟨h₃,h₄⟩ := endpoints hv hw (hl.trans_le hs) he
  have h := sub_le_sub (h₄.2 (shift _ h₂.1)) (h₃.2 (shift _ h₁.1))
  rw [← mul_sub,add_sub_add_right_eq_sub] at h
  exact (inv_mul_le_iff₀ hf).mp h

end TetrominoDeposition.Sh.Link.Track
