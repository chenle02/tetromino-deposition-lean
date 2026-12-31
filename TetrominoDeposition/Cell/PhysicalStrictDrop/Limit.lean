/-
Le Chen. Pass to the speed at the fixed tilt p / b(t), using all multiples of t. Book, Chapter
16 (L:line-speed in Chapter 4).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Whole
public import TetrominoDeposition.Cell.PhysicalScaleKappa

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

open Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {v : ℝ → ℝ}
  {G : Reader} {t : Time} {b ζ p l θ δ r : ℝ}

lemma divide_mean {j : ℕ} (hj : 0 < (j:ℝ)) (ht : 0 < (t:ℝ)) (hb : 0 < b)
    (L V : ℝ) (h : θ * ((L - ((j*t:Time):ℝ)*V)/b - j*p) ≤ (j:ℝ) * Real.log r) :
    θ * ((t:ℝ) * (L / ((j*t:Time):ℝ) - V) / b - p) ≤ Real.log r := by
  rw [NNReal.coe_mul,NNReal.coe_natCast] at h ⊢
  apply le_of_mul_le_mul_left _ hj
  refine le_trans (le_of_eq ?_) h
  field_simp

lemma speed_bound (hm : MarkedClocks α P N M) (hv : velocity P N (marks ∘ M) = v)
    (hg : Reads G t (v 0) b ζ p l) (hL : Loss P N M G θ δ)
    (ht : 0 < (t:ℝ)) (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (hθ : 0 < θ)
    (hr : 0 < r) (heq : rate θ δ l ζ = ENNReal.ofReal r) :
    θ * ((t:ℝ) * kappa v (p/b) / b - p) ≤ Real.log r := by
  have hmj : Tendsto (fun j : ℕ => (j:Time)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < t from ht)
  have hlim := (meanRatio_limit (cell_inputs hm) .output (p/b) 0).comp hmj
  unfold velocity at hv
  rw [hv] at hlim
  have h := ((((hlim.sub_const (v 0)).const_mul (t:ℝ)).div_const b).sub_const p).const_mul θ
  refine le_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  exact divide_mean (j := j) (by exact_mod_cast hj) ht hb _ _
    (whole_mean hm hg hL hb hz hl hθ hr heq j)

/-- The secant at p/b lies above the secant fixed by the inverse equation. -/
lemma speed_lower (hv : ConvexOn ℝ univ v) (ht : 0 < (t:ℝ)) (hb : 0 < b)
    (he : (t:ℝ) * kappa v (1/b) = b) (hp : 1 < p) :
    0 ≤ (t:ℝ) * kappa v (p/b) / b - p := by
  have hk := PhysicalScale.kappa_ratio_le hv (one_div_pos.mpr hb)
    (div_le_div_of_nonneg_right hp.le hb.le)
  have h₁ : p * kappa v (1/b) ≤ kappa v (p/b) := by
    have hp₀ := zero_lt_one.trans hp
    field_simp at hk
    linarith only [hk]
  rw [sub_nonneg,le_div_iff₀ hb]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht.le
  linarith only [h₂,congrArg (p * ·) he]

end TetrominoDeposition.Cell.PhysicalStrictDrop
