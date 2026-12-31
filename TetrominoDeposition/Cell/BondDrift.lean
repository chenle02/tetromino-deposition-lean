/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.BondTrial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

def plainMean (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (t : Time) :=
  ∫ ω, scoreFromZero N M .output 0 0 t ω ∂P

lemma bond_drift (h : Inputs (cellLaw α) P N M) (t : Time) :
    Real.exp (-1) * (α:ℝ) * sigma P N M t ≤
    2 * (plainMean P N M (t+1) - plainMean P N M t) := by
  let D := fun ω => bond (sampleScores N M ω) (initialWindow t) 0 0
  let S := scoreFromZero N M .output 0 0
  let F := (oneAttempt N M t).indicator fun _ => (1:ℝ)
  let Y := fun ω => |D ω| + D ω
  have hi : Integrable D P := bond_int h _ _ _
  have hj : Integrable Y P := hi.abs.add hi
  have hf : Integrable F P := (integrable_const _).indicator (attempt_meas h t)
  have ind : IndepFun F Y P := (attempt_indep h t).comp measurable_id
    (show Measurable (fun d : ℝ => |d|+d) from continuous_abs.measurable.add measurable_id)
  have ef : (∫ ω, F ω ∂P) = Real.exp (-1) * (α:ℝ) := by
    unfold F
    rw [integral_indicator (attempt_meas h t),setIntegral_const,
      smul_eq_mul,mul_one,attempt_mass h t]
  have ey : (∫ ω, Y ω ∂P) = sigma P N M t := by
    unfold Y
    rw [integral_add hi.abs hi,show (∫ ω, D ω ∂P) = 0 from bond_mean h _ _ _,add_zero]
    rfl
  have hs (r) : Integrable (S r) P := fromZero_int h _ _ _ _
  have hj' : Integrable (fun ω => S (t+1) ω - S t ω) P := (hs _).sub (hs _)
  rw [← ef,← ey,← ind.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    hj.aestronglyMeasurable]
  change _ ≤ 2 * ((∫ ω, S (t+1) ω ∂P) - ∫ ω, S t ω ∂P)
  rw [← integral_sub (hs _) (hs _),← integral_const_mul]
  refine integral_mono_ae (ind.integrable_mul hf hj) (hj'.const_mul _) ?_
  filter_upwards [search_event h.1] with ω hw
  have base : S t ω ≤ S (t+1) ω :=
    score_time_mono hw.1 hw.2 (M ω) .output 0 0 le_self_add
  by_cases hx : ω ∈ oneAttempt N M t
  · have gain := join_connection (side:=.output) (u:=0) (z:=1) (s:=1) (t:=t)
      hw.1 hw.2 (attempt_step (t:=t) hw.1 hx)
    have hd : D ω ≤ S (t+1) ω - S t ω := by
      simp only [scoringStart,later_zero,zero_mul,add_zero] at gain
      simp only [D,S,bond,sampleScores,scores,scoreFromZero,zero_add,add_zero] at gain ⊢
      exact sub_le_sub gain le_rfl
    unfold F Y
    rw [indicator_of_mem hx,one_mul]
    rcases le_total 0 (D ω) with hp|hn
    · rw [abs_of_nonneg hp]; linarith
    · rw [abs_of_nonpos hn]; linarith
  · unfold F
    rw [indicator_of_notMem hx,zero_mul]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr base)

end TetrominoDeposition.Cell
