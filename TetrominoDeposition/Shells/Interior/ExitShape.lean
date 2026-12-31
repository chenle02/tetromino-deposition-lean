/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- A portion with the same displacement sign as the full path can
be compared by a contraction at zero, including zero displacement. -/
lemma exit_contract (hf : F.Valid S v B₀) {s t z x e : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (he : 0 ≤ e) (he' : e ≤ 1)
    (hx : z = e*x) : F.Φ t z ≤ e * F.Φ s x := by
  have ht := hs.trans hst
  have hz := hf.decreasing 0 t 0 le_rfl ht
  rw [hf.at_zero,abs_zero,mul_zero] at hz
  apply (hf.dual t z ht).2
  rintro _ ⟨p,hp,rfl⟩
  have h₀ := (hf.dual t 0 ht).1 (mem_image_of_mem _ hp)
  have h₁ := (hf.dual t x ht).1 (mem_image_of_mem _ hp)
  simp only [mul_zero] at h₀
  rw [hx]
  calc
    _ = e * (p*x - t*Variables.kappa v p) +
        (1-e) * (0 - t*Variables.kappa v p) := by ring
    _ ≤ e * F.Φ s x + (1-e)*0 :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁.trans (hf.decreasing s t x hs hst)) he)
        (mul_le_mul_of_nonneg_left (h₀.trans hz) (sub_nonneg.mpr he'))
    _ = _ := by ring

lemma exit_factor {d D W z x : ℝ} (hd : 0 < d) (hD : d < D) (hW : 0 < W)
    (hz : |z| ≤ 2*D*W) (hx : |z|+d*W ≤ |x|) (hs : 0 ≤ z*x) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ z = e*x ∧ (2*D+d)*e ≤ 2*D := by
  have h₀ : 0 < |x| := (by positivity : 0 < |z|+d*W).trans_le hx
  have h₁ : x ≠ 0 := abs_pos.mp h₀
  have hu : z / x = |z| / |x| := by
    rw [← abs_div,abs_of_nonneg]
    rw [div_eq_mul_inv]
    rcases le_total 0 x with h|h
    · exact mul_nonneg (nonneg_of_mul_nonneg_left hs (h.lt_of_ne (Ne.symm h₁)))
        (inv_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (nonpos_of_mul_nonneg_left hs (h.lt_of_ne h₁)) (inv_nonpos.mpr h)
  refine ⟨z/x,?_,?_,(div_mul_cancel₀ z h₁).symm,?_⟩
  · rw [hu]
    positivity
  · rw [hu,div_le_one h₀]
    linarith [mul_pos hd hW]
  · rw [hu,← mul_div_assoc,div_le_iff₀ h₀]
    have hD' := hd.trans hD
    linarith only [mul_le_mul_of_nonneg_left hz hd.le,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*D by positivity)]

end TetrominoDeposition.Shells.Interior
