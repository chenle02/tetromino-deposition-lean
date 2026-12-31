/-
Le Chen. Measurability in time for clause (c). Along good clocks the flow is constant just to
the right of each time (no ring in a short window), so the probability that some gradient in a
finite set exceeds a level is right-continuous in the age, hence measurable. (M8).
-/
module

public import TetrominoDeposition.Speed.GradientMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The gradient at age t read from the flow from the straight start. -/
def gradFlow (u t : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  X.d * grad (flow realStep (X.N ω) (marks (X.B ω)) 0 (fun y : ℤ => u / X.d * y)
    (X.physical t)) i

lemma gradient_eq_gradFlow {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (u t : ℝ) (i : ℤ) : X.gradient 0 t u i ω = gradFlow X u t i ω := by
  have e : (X.slab 0 t).val.2 = X.physical t := by rw [slab_zero_eq]; rfl
  rw [gradient_flow X hn hd, slab_zero_start, e]
  rfl

lemma gradFlow_measurable (u t : ℝ) (i : ℤ) : Measurable (gradFlow X u t i) := by
  have m (x : ℤ) : Measurable (fun ω => flow realStep (X.N ω) (marks (X.B ω)) 0
      (fun y : ℤ => u / X.d * y) (X.physical t) x) :=
    (flowAt_measurable 0 (X.physical t) x).comp
      ((record_measurable X).prodMk measurable_const)
  exact measurable_const.mul ((m (i+1)).sub (m i))

lemma physical_continuous : Continuous X.physical :=
  continuous_real_toNNReal.comp (continuous_id.div_const _)

/-- On good clocks a flow value is eventually constant to the right in the age. -/
lemma flow_right_const {n : Counts} (hn : good n) (b : Marks) (h : Profile ℝ) (x : ℤ) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, flow realStep n b 0 h (X.physical s) x =
      flow realStep n b 0 h (X.physical t) x := by
  have hq := quiet_right hn.1 b x (X.physical t)
  rw [eventually_nhdsWithin_iff] at hq
  have hq' := ((physical_continuous X).tendsto t).eventually hq
  filter_upwards [nhdsWithin_le_nhds hq', self_mem_nhdsWithin] with s hs hts
  have hle : X.physical t ≤ X.physical s := physical_mono (X := X) (le_of_lt hts)
  rcases hle.lt_or_eq with hlt | heq
  · exact (flow_quiet reads_real hn 0 h hle (hs hlt)).symm
  · rw [heq]

lemma gradFlow_right_const {ω : Ω} (hn : good (X.N ω)) (u : ℝ) (J : Finset ℤ) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, ∀ i ∈ J, gradFlow X u s i ω = gradFlow X u t i ω := by
  refine (eventually_all_finset J).2 fun i _ => ?_
  filter_upwards [flow_right_const X hn (marks (X.B ω)) (fun y : ℤ => u / X.d * y) (i+1) t,
    flow_right_const X hn (marks (X.B ω)) (fun y : ℤ => u / X.d * y) i t] with s h1 h0
  unfold gradFlow grad
  rw [h1, h0]

/-- The event that some gradient in J exceeds K at age t. -/
def exceed (u K : ℝ) (J : Finset ℤ) (t : ℝ) : Set Ω :=
  {ω | ∃ i ∈ J, K < |gradFlow X u t i ω|}

lemma exceed_measurable (u K : ℝ) (J : Finset ℤ) (t : ℝ) : MeasurableSet (exceed X u K J t) := by
  have e : exceed X u K J t = ⋃ i ∈ J, {ω | K < |gradFlow X u t i ω|} := by
    ext ω; simp [exceed]
  rw [e]
  exact Finset.measurableSet_biUnion J fun i _ =>
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (gradFlow_measurable X u t i))

/-- The exceedance probability is right-continuous in the age. -/
lemma exceed_rightContinuous (u K : ℝ) (J : Finset ℤ) :
    IsRightContinuous (fun t => X.law.real (exceed X u K J t)) := by
  intro t
  have hI (s : ℝ) : X.law.real (exceed X u K J s) =
      ∫ ω, (exceed X u K J s).indicator (fun _ => (1:ℝ)) ω ∂X.law :=
    (integral_indicator_one (exceed_measurable X u K J s)).symm
  show Tendsto _ _ _
  simp only [hI]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun s => (measurable_const.indicator
      (exceed_measurable X u K J s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun ω => ?_) (integrable_const 1) ?_
  · unfold Set.indicator; split_ifs <;> simp
  · filter_upwards [search_event X.clocks.1] with ω hω
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [gradFlow_right_const X hω.1 u J t] with s hs
    have hm : ω ∈ exceed X u K J s ↔ ω ∈ exceed X u K J t := by
      simp only [exceed, mem_ofPred_eq]
      exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, hs i hi ▸ h⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, (hs i hi).symm ▸ h⟩⟩
    unfold Set.indicator
    by_cases h : ω ∈ exceed X u K J t
    · rw [if_pos (hm.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hm.1 h')), if_neg h]

/-- The integrand of clause (c), in the form, is measurable. -/
lemma tight_measurable (u K : ℝ) (J : Finset ℤ) :
    Measurable (fun t : ℝ => (X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|}).toReal) := by
  have e : (fun t : ℝ => (X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|}).toReal) =
      fun t => X.law.real (exceed X u K J t) := by
    funext t
    rw [measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [search_event X.clocks.1] with ω hω
    simp only [exceed, gradient_eq_gradFlow X hω.1 hω.2]
    rfl
  rw [e]
  exact (exceed_rightContinuous X u K J).stronglyMeasurable.measurable

end TetrominoDeposition.Speed
