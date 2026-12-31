/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.AbsoluteMean
public import TetrominoDeposition.Cell.RealDeviation
public import TetrominoDeposition.Cell.UpperMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

open scoped Topology

lemma limit_envelope (v η C c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : Time => v / (t : ℝ) + 2*η +
      C * Real.exp (-c * (t : ℝ)) * (2*v)) atTop (𝓝 (2*η)) := by
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h₁ : Tendsto (fun t : Time => v / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hc)
  simpa only [comp_def,neg_mul,zero_add,mul_zero,zero_mul,add_zero] using
    (h₁.add_const (2*η)).add ((h₂.const_mul C).mul_const (2*v))

lemma mean_limit (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) :
    let v := lineSpeed P N B side u
    Tendsto (fun t : Time => ∫ ω, |scoreFromZero N B side u z t ω / (t : ℝ) - v| ∂P)
      atTop (𝓝 0) := by
  let v := lineSpeed P N B side u
  have hv : 0 ≤ v := zero_le_one.trans (speed_bounds h side u).1
  refine tendsto_order.mpr ⟨fun _ h₀ => Eventually.of_forall fun _ =>
    h₀.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨C,c,_,hc,he⟩ := lower_deviation h side u (ε/4) hp
  have he' := (limit_envelope v (ε/4) C c hc).eventually
    (gt_mem_nhds (show 2*(ε/4) < ε by linarith))
  filter_upwards [eventually_ge_atTop (1 : Time),he'] with t ht hd
  have h₀ : 0 < t := zero_lt_one.trans_le ht
  have hn : 0 ≤ᵐ[P] fun ω => scoreFromZero N B side u z t ω / (t : ℝ) :=
    (search_event h.1).mono fun ω hw => div_nonneg
      (lineScore_nonneg hw.1 hw.2) t.coe_nonneg
  have e := lower_error (ratio_integrable h side u z t) hn hv hp.le
    (mean_ratio_le h side u z h₀)
  exact lt_of_le_of_lt (e.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (he z t ht) (by positivity)) _)) hd

end TetrominoDeposition.Cell
