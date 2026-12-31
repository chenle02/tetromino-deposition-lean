/-
Le Chen. Unboundedness of the physical mean for the selection of times. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Cell.SpatialLogClosure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Cell.Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma deviation_le {X : Ω → ℝ} (hi : Integrable X P) (a : ℝ) :
    (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) ≤ 2 * ∫ ω, |X ω - a| ∂P := by
  let b := ∫ ω, X ω ∂P
  have h : |b-a| ≤ ∫ ω, |X ω - a| ∂P := by
    have hh := abs_integral_le_integral_abs (μ := P) (f := fun ω => X ω - a)
    rw [integral_sub hi (integrable_const _)] at hh
    simpa [b] using hh
  have hd : Integrable (fun ω => |X ω - a|) P := (hi.sub (integrable_const _)).abs
  calc
    _ ≤ ∫ ω, |X ω - a| + |b-a| ∂P := by
      refine integral_mono (hi.sub (integrable_const b)).abs
        (hd.add (integrable_const _)) fun ω => ?_
      change |X ω - b| ≤ |X ω - a| + |b-a|
      rw [abs_sub_comm b]
      exact abs_sub_le _ _ _
    _ ≤ _ := by rw [integral_add hd (integrable_const _), two_mul]; simpa using h

lemma mean_unbounded (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (u : ℝ) :
    ¬ BddAbove (affineMean P N B u '' Ici 0) := by
  obtain ⟨c,_,t₀,hc,_,ht₀,hl⟩ := spatialLog α hα
  rintro ⟨M,hM⟩
  let A := (2 * M)^4 + 1
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨b,hb⟩ := log_allowance (div_pos hc ha)
  let t := max t₀ b
  have ht : 0 < t := lt_of_lt_of_le (by linarith : 0 < t₀) (le_max_left _ _)
  let s : Time := ⟨t,ht.le⟩
  have hm : affineMean P N B u t ≤ M := hM (mem_image_of_mem _ ht.le)
  have hd : scoreMAD P N B s u ≤ 2*M := by
    have hd' := deviation_le (score_int h s 0 u) (t * velocity P N (marks ∘ B) u)
    have hh : t.toNNReal = s := by ext; exact Real.coe_toNNReal t ht.le
    simp only [affineMean, affineScore, add_zero, mul_zero, hh] at hm
    exact hd'.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have h4 : scoreMAD P N B s u ^ 4 ≤ A :=
    (pow_le_pow_left₀ (mad_nonneg _ _ _ _ _) hd 4).trans (le_add_of_nonneg_right zero_le_one)
  have hlow := (hl Ω P N B h s (le_max_left _ _) u).1
  have hup := mul_lt_mul_of_pos_left (hb t (le_max_right _ _)).2 ha
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at hup
  exact (not_lt_of_ge (hlow.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))) hup

end TetrominoDeposition.Speed.RaysPaths
