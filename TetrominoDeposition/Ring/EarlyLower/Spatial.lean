/-
Le Chen. The diagonal contribution to the spatial variance. Book L:rc-early, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.BinSum
public import TetrominoDeposition.Ring.EarlyLower.Split
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} [NeZero L] {H : Ω → Surface L}

/-- Each bin has its own low event. Nonnegative covariances allow the
variances of all its unnormalized totals to be added. -/
lemma spatial_variance {b η h : ℝ} (hb : 0 < b) (hη : 0 < η) (hw : b^2 ≤ (L:ℝ))
    (hx : ∀ x, MemLp (fun ω => H ω x) 2 P) (hmean : ∀ x, h+b ≤ ∫ ω, H ω x ∂P)
    (hc : ∀ x y, 0 ≤ covariance (fun ω => H ω x) (fun ω => H ω y) P)
    (he : ∀ z : ℤ, ∃ E : Set Ω, MeasurableSet E ∧ η ≤ P.real E ∧
      ∀ ω ∈ E, ∀ x : ZMod L, |(x.val:ℝ) - z| ≤ 2*b^2 → H ω x ≤ h) :
    η/2 * b^4 / (L:ℝ) ≤ variance (mean ∘ H) P := by
  obtain ⟨m,I,z,hsum,hwidth,hsize⟩ := split_ring (pow_pos hb 2) hw
  let G := fun j ω => ∑ x ∈ I j, H ω x
  have hg (j) : MemLp (G j) 2 P :=
    memLp_finsetSum (I j) (f := fun x ω => H ω x) (fun x _ => hx x)
  have hdiag (j) : η*b^2*((I j).card:ℝ)^2 ≤ variance (G j) P := by
    obtain ⟨E,me,hp,hd⟩ := he (z j)
    rw [show η*b^2*((I j).card:ℝ)^2 = η*(((I j).card:ℝ)*b)^2 by ring]
    exact bin_drop (X := fun x ω => H ω x) (I j) hx hb hmean me hp
      (fun ω hω x hi => hd ω hω x (hwidth j x hi))
  have hbound : η*b^2*((L:ℝ)*b^2/2) ≤ variance (fun ω => ∑ x, H ω x) P := by
    refine (mul_le_mul_of_nonneg_left hsize (show 0 ≤ η*b^2 by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (s := Finset.range m) (fun j _ => hdiag j)).trans ?_
    have eq : (fun ω => ∑ j ∈ Finset.range m, G j ω) = fun ω => ∑ x, H ω x :=
      funext fun ω => hsum (H ω)
    rw [← eq]
    exact variance_bins (X := G) (fun j _ => hg j)
      (fun i j => covariance_bins (X := fun x ω => H ω x) (I i) (I j) hx hc)
  have hp : 0 < (L:ℝ) := (pow_pos hb 2).trans_le hw
  simp only [comp_def,mean,div_eq_mul_inv,variance_mul_const]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))
  field_simp

end TetrominoDeposition.Ring.Early
