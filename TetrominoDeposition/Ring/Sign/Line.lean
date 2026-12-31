/-
Le Chen. The speed on the line bounds the speed of every ring. For T:ring-sign: Book, Chapter
13.
-/
module

public import TetrominoDeposition.Ring.Sign.Limit
public import TetrominoDeposition.Ring.SpeedClosure
public import TetrominoDeposition.Cell.SpeedLowerClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- The speed of the ring exists: it is siteSpeed. -/
theorem site_rate.{u} {L : ℕ} [NeZero L] (ha : Admissible L μ) :
    RingRate.{u} μ L (siteSpeed L μ) := by
  intro S _ P _ N B h
  have hc := clock_law ha h
  have hs := (((fixedSpeeds.{u} L μ ha S P).2 N B _ h hc).2).2 0
  refine ⟨fun t => ((hc.2.2.2.2.2.2.2 t).2.2.2.2.1 0).integrable one_le_two, ?_⟩
  have hm := mean_of_l1 hs.1 hs.2
  simp only [integral_div] at hm
  rw [siteSpeed_eq]
  exact hm

omit [IsProbabilityMeasure μ] in
/-- The height on the line exists on every space with clocks and marks. -/
theorem flat_exists {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Marks} (h : Inputs μ P N B) : ∃ H, FlatLine P N B H := by
  obtain ⟨-, -, -, U, _V, -, -, hU⟩ := graphicalConstruction.{0}
  refine ⟨fun ω => U (N ω) (B ω) 0 0, ?_⟩
  filter_upwards [Cell.search_event h.1] with ω hω
  exact ((hU (N ω) hω.1 (B ω)).1.1 0 0).1

/-- The mean height at a site of the ring, as a function of the law of the marks alone. -/
def ringMean (μ : Measure Mark) [IsProbabilityMeasure μ] (j : ℕ) (t : Time) : ℝ :=
  ∫ n : ℕ, (∫ z, height z n 0 ∂streamLaw (j+5) μ) ∂poissonMeasure (((j+5 : ℕ) : ℝ≥0) * t)

section Space

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Marks} {H : S → Time → Profile ℕ}

lemma nearby_int (h : Inputs μ P N B) (j : ℕ) (t : Time) (x : ZMod (j+5)) :
    Integrable (fun ω => nearby N B j ω t x) P :=
  (own_time (large_admissible j) (relabel_inputs (j+5) h) t (fun p => p x) fun w hw => by
    have := run_bounds (large_admissible (μ := μ) j).1 hw x
    rw [abs_of_nonneg this.1]
    exact this.2).1

/-- The mean height on the line is a limit that depends on the law of the marks alone. -/
theorem line_mean (h : Inputs μ P N B) (hH : FlatLine P N B H) (t : Time) :
    Tendsto (fun j => ringMean μ j t) atTop (𝓝 (∫ ω, (H ω t 0 : ℝ) ∂P)) := by
  have hl := ring_to_line h hH t 0
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hl
  have e : ringMean μ j t = ∫ ω, nearby N B j ω t ((0:ℤ) : ZMod (j+5)) ∂P := by
    rw [Int.cast_zero]
    exact (own_time (large_admissible j) (relabel_inputs (j+5) h) t (fun p => p 0) fun w hw => by
      have := run_bounds (large_admissible (μ := μ) j).1 hw 0
      rw [abs_of_nonneg this.1]
      exact this.2).2.2.symm
  rw [e, Real.dist_eq, ← integral_sub (nearby_int h j t _) (line_int h hH t 0)]
  exact abs_integral_le_integral_abs

/-- All columns of the line have one speed, in mean. -/
theorem line_l1 (h : Inputs μ P N B) (hH : FlatLine P N B H) (z : ℤ) :
    Tendsto (fun t : Time => ∫ ω, |(H ω t z : ℝ) / (t:ℝ) - Cell.lineSpeed P N B .output 0| ∂P)
      atTop (𝓝 0) := by
  have hs := (((Cell.lineSpeedLower.2 μ S P N B h .output 0).2.2.2 z).2)
  refine hs.congr fun t => integral_congr_ae ?_
  filter_upwards [line_score h hH] with ω hω
  rw [hω z t]

/-- **No ring is faster than the line.** -/
theorem site_le_line (hc : CutChoice) {L : ℕ} [NeZero L] (ha : Admissible L μ)
    (h : Inputs μ P N B) (hH : FlatLine P N B H) :
    siteSpeed L μ ≤ Cell.lineSpeed P N B .output 0 := by
  let v := Cell.lineSpeed P N B .output 0
  have iH (t : Time) (i : ℕ) := line_int h hH t (i:ℤ)
  -- at a fixed time, on the line
  have fixed (t : Time) : siteSpeed L μ * t ≤
      ∑ i ∈ Finset.range L, ∫ ω, |(H ω t i : ℝ) - v * t| ∂P + v * t := by
    have hl : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range L,
        ∫ ω, |nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i| ∂P) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range L) fun (i : ℕ) _ => ring_to_line h hH t (i:ℤ)
      rwa [Finset.sum_const_zero] at this
    have hl' := (hl.add_const (∑ i ∈ Finset.range L, ∫ ω, |(H ω t i : ℝ) - v * t| ∂P)).add_const
      (v * t)
    rw [zero_add] at hl'
    refine ge_of_tendsto hl' ?_
    filter_upwards [eventually_ge_atTop L] with j hj
    have hM : L ≤ j+5 := by omega
    have hr := relabel_inputs (j+5) h
    obtain ⟨mk, hx, hi⟩ := own_law (j+5) hr
    have hf := front_time hc ha hM hx mk.eval (total_law (j+5) hr.1 t)
      (hi.comp (measurable_pi_apply t) measurable_id)
    have i₁ (i : ℕ) : Integrable
        (fun ω => |nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i|) P :=
      ((nearby_int h j t _).sub (iH t i)).abs
    have i₂ (i : ℕ) : Integrable (fun ω => |(H ω t i : ℝ) - v * t|) P :=
      ((iH t i).sub (integrable_const _)).abs
    have s₁ : Integrable (fun ω => ∑ i ∈ Finset.range L,
        |nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i|) P :=
      integrable_finsetSum _ fun i _ => i₁ i
    have s₂ : Integrable (fun ω => ∑ i ∈ Finset.range L, |(H ω t i : ℝ) - v * t|) P :=
      integrable_finsetSum _ fun i _ => i₂ i
    have s₁₂ : Integrable (fun ω => ∑ i ∈ Finset.range L,
        |nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i| +
        ∑ i ∈ Finset.range L, |(H ω t i : ℝ) - v * t|) P := s₁.add s₂
    refine hf.2.trans ?_
    calc ∫ ω, front L (nearby N B j ω t) ∂P ≤ ∫ ω, (∑ i ∈ Finset.range L,
          |nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i| +
          ∑ i ∈ Finset.range L, |(H ω t i : ℝ) - v * t|) + v * t ∂P := by
          refine integral_mono hf.1 (s₁₂.add (integrable_const _)) fun ω => ?_
          refine front_le.mpr fun i hi => ?_
          have h₁ := Finset.single_le_sum (s := Finset.range L)
            (f := fun i : ℕ => |nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)
          have h₂ := Finset.single_le_sum (s := Finset.range L)
            (f := fun i : ℕ => |(H ω t i : ℝ) - v * t|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)
          have h₃ := le_abs_self (nearby N B j ω t ((i:ℤ) : ZMod (j+5)) - H ω t i)
          have h₄ := le_abs_self ((H ω t i : ℝ) - v * t)
          simp only [Int.cast_natCast] at h₁ h₂ h₃ h₄ ⊢
          linarith
      _ = _ := by
          rw [integral_add s₁₂ (integrable_const _), integral_add s₁ s₂,
            integral_finsetSum _ fun i _ => i₁ i, integral_finsetSum _ fun i _ => i₂ i,
            integral_const, probReal_univ, one_smul]
  -- divide by the time
  have ht : Tendsto (fun t : Time => ∑ i ∈ Finset.range L,
      ∫ ω, |(H ω t i : ℝ) / (t:ℝ) - v| ∂P + v) atTop (𝓝 v) := by
    have := (tendsto_finsetSum (Finset.range L) fun (i : ℕ) _ => line_l1 h hH (i:ℤ)).add_const v
    rwa [Finset.sum_const_zero, zero_add] at this
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : Time)] with t t0
  have tp : (0:ℝ) < t := NNReal.coe_pos.mpr t0
  have := fixed t
  refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) tp
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have e : (H ω t i : ℝ) - v * t = ((H ω t i : ℝ) / t - v) * t := by field_simp
  simp only
  rw [e, abs_mul, abs_of_pos tp]

end Space

/-- The speed on the line exists and is the same on every space. -/
theorem line_rate.{u} {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Marks} {H : S → Time → Profile ℕ} (h : Inputs μ P N B)
    (hH : FlatLine P N B H) : LineRate.{u} μ (Cell.lineSpeed P N B .output 0) := by
  intro S' _ P' _ N' B' h' H' hH'
  refine ⟨fun t => line_int h' hH' t 0, ?_⟩
  have hm := mean_of_l1 (fun t : Time => (line_int h hH t 0).div_const (t:ℝ)) (line_l1 h hH 0)
  simp only [integral_div] at hm
  refine hm.congr fun t => ?_
  rw [tendsto_nhds_unique (line_mean h hH t) (line_mean h' hH' t)]

end TetrominoDeposition.Ring.Sign
