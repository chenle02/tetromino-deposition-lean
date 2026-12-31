/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Pass the exponential
estimate to the large-time speed. Adapted from Cell.PhysicalStrictDrop modules Whole and
Limit.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofPartition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Drop

open Cell Endgame Function Cell.PhysicalStrictDrop
open scoped ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {G : Reader} {t : Time} {v b ζ p l θ δ r : ℝ}

def whole (N : Ω → Counts) (t : Time) (v b p : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  (scoreFromZero N (fun _ => Upright.M) .output (p/b) 0 (j*t) ω - ((j*t:Time):ℝ)*v)/b - j*p

lemma whole_exp (hm : Clocks P N) (hg : Reads G t v b ζ p l)
    (hL : Loss P N G θ δ) (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (ht : 0 < θ)
    (j : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * whole N t v b p j ω)) ∂P) ≤ rate θ δ l ζ ^ j := by
  refine le_trans (lintegral_mono_ae ?_) (partition_bound hm hg hL j 0)
  filter_upwards [search_event hm] with ω hω
  obtain ⟨x,q,hq,he⟩ := FixedTails.attain (m := Upright.M) hω.1
    (initialWindow (j*t)) 0 (p/b)
  have hu := path_bound (a := Upright.M) hω.1 hg hb hz hl ht (j := j) (x := x)
    (y := 0) (q := q) (z := 0) hq (by simp [mul_nonneg hz.le (sq_nonneg b)])
  change scoreFromZero N (fun _ => Upright.M) .output (p/b) 0 (j*t) ω = _ at he
  simpa only [whole,he,pathScore,PhysicalStrictDrop.offset,Int.cast_zero,sub_self,abs_zero,
    zero_div,mul_zero,sub_zero] using hu

lemma whole_mean (hm : Clocks P N) (hg : Reads G t v b ζ p l)
    (hL : Loss P N G θ δ) (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (ht : 0 < θ)
    (hr : 0 < r) (heq : rate θ δ l ζ = ENNReal.ofReal r) (j : ℕ) :
    θ * (((∫ ω, scoreFromZero N (fun _ => Upright.M) .output (p/b) 0 (j*t) ω ∂P) -
      ((j*t:Time):ℝ)*v)/b - j*p) ≤ (j:ℝ) * Real.log r := by
  have hi := fromZero_int (bar_inputs hm) .output (p/b) 0 (j*t)
  have hj : Integrable (fun ω => scoreFromZero N (fun _ => Upright.M) .output (p/b) 0 (j*t) ω -
      ((j*t:Time):ℝ)*v) P := hi.sub (integrable_const (((j*t:Time):ℝ)*v))
  have hk : Integrable (whole N t v b p j) P :=
    (hj.div_const b).sub (integrable_const _)
  have he := whole_exp hm hg hL hb hz hl ht j
  rw [heq] at he
  have hu := mean_bound hk ht hr he
  unfold whole at hu
  rw [integral_sub (hj.div_const b) (integrable_const _),integral_div,
    integral_sub hi (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at hu
  exact hu

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v : ℝ → ℝ}
  {G : Reader} {t : Time} {b ζ p l θ δ r : ℝ}

lemma speed_bound (hm : Clocks P N) (hv : Cell.velocity P N (fun _ => Upright.M) = v)
    (hg : Reads G t (v 0) b ζ p l) (hL : Loss P N G θ δ)
    (ht : 0 < (t:ℝ)) (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (hθ : 0 < θ)
    (hr : 0 < r) (heq : rate θ δ l ζ = ENNReal.ofReal r) :
    θ * ((t:ℝ) * kappa v (p/b) / b - p) ≤ Real.log r := by
  have hmj : Tendsto (fun j : ℕ => (j:Time)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < t from ht)
  have hlim := (meanRatio_limit (bar_inputs hm) .output (p/b) 0).comp hmj
  unfold Cell.velocity at hv
  rw [hv] at hlim
  have h := ((((hlim.sub_const (v 0)).const_mul (t:ℝ)).div_const b).sub_const p).const_mul θ
  refine le_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  exact divide_mean (j := j) (by exact_mod_cast hj) ht hb _ _
    (whole_mean hm hg hL hb hz hl hθ hr heq j)

end

end Drop

end TetrominoDeposition.Sh.Upright.Ratios
