/-
Le Chen. The exponential bound for the full score at one fixed physical tilt. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Dominate
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Partition
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Jensen
public import TetrominoDeposition.Cell.FixedTailsTilt
public import TetrominoDeposition.Cell.RatioLimit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {G : Reader} {t : Time} {v b ζ p l θ δ r : ℝ}

def whole (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b p : ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  (scoreFromZero N (marks ∘ M) .output (p/b) 0 (j*t) ω - ((j*t:Time):ℝ)*v)/b - j*p

lemma whole_exp (hm : MarkedClocks α P N M) (hg : Reads G t v b ζ p l)
    (hL : Loss P N M G θ δ) (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (ht : 0 < θ)
    (j : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * whole N M t v b p j ω)) ∂P) ≤ rate θ δ l ζ ^ j := by
  refine le_trans (lintegral_mono_ae ?_) (partition_bound hm hg hL j 0)
  filter_upwards [search_event hm.1] with ω hω
  obtain ⟨x,q,hq,he⟩ := FixedTails.attain (m := marks (M ω)) hω.1
    (initialWindow (j*t)) 0 (p/b)
  have hu := path_bound (a := marks (M ω)) hω.1 hg hb hz hl ht (j := j) (x := x)
    (y := 0) (q := q) (z := 0) hq (by simp [mul_nonneg hz.le (sq_nonneg b)])
  change scoreFromZero N (marks ∘ M) .output (p/b) 0 (j*t) ω = _ at he
  simpa only [whole,he,pathScore,offset,Int.cast_zero,sub_self,abs_zero,
    zero_div,mul_zero,sub_zero] using hu

lemma whole_mean (hm : MarkedClocks α P N M) (hg : Reads G t v b ζ p l)
    (hL : Loss P N M G θ δ) (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (ht : 0 < θ)
    (hr : 0 < r) (heq : rate θ δ l ζ = ENNReal.ofReal r) (j : ℕ) :
    θ * (((∫ ω, scoreFromZero N (marks ∘ M) .output (p/b) 0 (j*t) ω ∂P) -
      ((j*t:Time):ℝ)*v)/b - j*p) ≤ (j:ℝ) * Real.log r := by
  have hi := fromZero_int (cell_inputs hm) .output (p/b) 0 (j*t)
  have hj : Integrable (fun ω => scoreFromZero N (marks ∘ M) .output (p/b) 0 (j*t) ω -
      ((j*t:Time):ℝ)*v) P := hi.sub (integrable_const (((j*t:Time):ℝ)*v))
  have hk : Integrable (whole N M t v b p j) P :=
    (hj.div_const b).sub (integrable_const _)
  have he := whole_exp hm hg hL hb hz hl ht j
  rw [heq] at he
  have hu := mean_bound hk ht hr he
  unfold whole at hu
  rw [integral_sub (hj.div_const b) (integrable_const _),integral_div,
    integral_sub hi (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at hu
  exact hu

end TetrominoDeposition.Cell.PhysicalStrictDrop
