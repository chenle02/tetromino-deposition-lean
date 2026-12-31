/-
Le Chen. A fresh displacement adds only its centred second moment to the expected squared
residual. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Horizon
public import TetrominoDeposition.Ages.TailMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {Z Y : Ω → ℤ} {k K u s D w : ℝ}

lemma steer_square (hg : X.GoodStart k K u s D w Y) (hc : 0 < k) (hw : 0 < w)
    (x m : ℝ) :
    Integrable (fun ω => (x - (Y ω:ℝ) - m)^2) X.law ∧
    (∫ ω, (x - (Y ω:ℝ) - m)^2 ∂X.law) ≤
      (x - (m + ∫ v, (Y v:ℝ) ∂X.law))^2 + (tailMomentConstant k K * w)^2 := by
  let a := ∫ v, (Y v:ℝ) ∂X.law
  let f (ω : Ω) := (Y ω:ℝ) - a
  let b := x - (m+a)
  have hi : Integrable f X.law := hg.1.sub (integrable_const _)
  have ht (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z*w < |f ω|} ≤ K * Real.exp (-k*z) :=
    (le_add_of_nonneg_right measureReal_nonneg).trans (hg.2.2 z hz)
  obtain ⟨_,hi',_,hb⟩ := tail_moments hi.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hc hw ht
  simp only [sq_abs] at hi' hb
  have h0 : (∫ ω, f ω ∂X.law) = 0 := by
    unfold f
    rw [integral_sub hg.1 (integrable_const a),integral_const,probReal_univ,one_smul]
    exact sub_self a
  have he : (fun ω => (x - (Y ω:ℝ) - m)^2) =
      (fun ω => b^2 + (f ω)^2 - 2*b*f ω) := by
    funext ω
    unfold f b
    ring
  have ha : Integrable (fun ω => b^2 + (f ω)^2) X.law := (integrable_const _).add hi'
  rw [he]
  refine ⟨ha.sub (hi.const_mul (2*b)),?_⟩
  rw [integral_sub ha (hi.const_mul (2*b)),integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul,integral_const_mul,h0,mul_zero,sub_zero]
  exact add_le_add le_rfl hb

lemma steer_variance (hl : IdentDistrib Z Y X.law X.law) (hg : X.GoodStart k K u s D w Y)
    (hc : 0 < k) (hw : 0 < w) (δ x m S R : ℝ) :
    Integrable (fun ω => δ + ((x - (Z ω:ℝ) - m)^2 + S)/R^2) X.law ∧
    (∫ ω, δ + ((x - (Z ω:ℝ) - m)^2 + S)/R^2 ∂X.law) ≤
      δ + ((x - (m + ∫ v, (Y v:ℝ) ∂X.law))^2 +
        (S + (tailMomentConstant k K * w)^2))/R^2 := by
  obtain ⟨hi,hb⟩ := steer_square hg hc hw x m
  let F (i : ℤ) := δ + ((x - (i:ℝ) - m)^2 + S)/R^2
  have he := hl.comp (measurable_of_countable F)
  have hs : Integrable (fun ω => (x - (Y ω:ℝ) - m)^2 + S) X.law :=
    hi.add (integrable_const _)
  have hd := hs.div_const (R^2)
  have hY : Integrable (F ∘ Y) X.law := (integrable_const δ).add hd
  refine ⟨he.integrable_iff.mpr hY,he.integral_eq.le.trans ?_⟩
  simp only [Function.comp_apply,F]
  rw [integral_add (integrable_const _) hd,integral_div,integral_add hi (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hb]) (sq_nonneg R))

end TetrominoDeposition.Ages.Diagram
