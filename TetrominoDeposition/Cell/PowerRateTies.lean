/-
Le Chen. Under the clock law, two tags never both rise on an interval of a fine grid, and a
tag never rises by two there: the two events below are null. They are measurable events of the
field, so they pass to the field with added launches. Book, Chapter 15 (the added launches are
at new times).
-/
module

public import TetrominoDeposition.Cell.RateChangeLaws
public import TetrominoDeposition.Cell.PoissonPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical

lemma poisson_one (r : Time) : poissonMeasure r {c : ℕ | 1 ≤ c} ≤ (r : ℝ≥0∞) := by
  have e : {c : ℕ | 1 ≤ c} = ({0} : Set ℕ)ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    omega
  rw [e, prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.add_one_le_exp (-(r : ℝ))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  linarith

lemma poisson_two (r : Time) : poissonMeasure r {c : ℕ | 2 ≤ c} ≤ (r : ℝ≥0∞) ^ 2 := by
  have e : {c : ℕ | 2 ≤ c} = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_singleton_iff]
    omega
  have hr : (0 : ℝ) ≤ r := r.2
  rw [e, prob_compl_eq_one_sub ((measurableSet_singleton 0).union (measurableSet_singleton 1)),
    measure_union (by simp) (measurableSet_singleton 1), poissonMeasure_singleton,
    poissonMeasure_singleton, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.add_one_le_exp (-(r : ℝ))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one,
    Nat.factorial_one]
  nlinarith [mul_nonneg hr (Real.exp_pos (-(r : ℝ))).le]

/-! ### The grid and the two events -/

/-- The grid of mesh T/(m+1). -/
def grid (T : Time) (m k : ℕ) : Time := k * T / (m + 1)

lemma grid_succ (T : Time) (m k : ℕ) : grid T m (k + 1) = grid T m k + T / (m + 1) := by
  unfold grid
  push_cast
  ring

lemma grid_mono (T : Time) (m : ℕ) : Monotone (grid T m) :=
  monotone_nat_of_le_succ fun k => by rw [grid_succ]; exact le_self_add

lemma grid_step (T : Time) (m k : ℕ) : grid T m (k + 1) - grid T m k = T / (m + 1) := by
  rw [grid_succ, add_tsub_cancel_left]

lemma intensity_le (α : unitInterval) (e : Bool) : intensity α e ≤ 1 := by
  unfold intensity
  split_ifs
  · exact fraction_le α
  · exact tsub_le_self

/-- For every mesh, both tags rise in one interval of the grid. -/
def Tie (p q : Tag) (T : Time) : Set ClockField :=
  ⋂ m : ℕ, ⋃ j ∈ Finset.range (m + 1), {x | 1 ≤ bins (fun _ => grid T m) x (p, j) ∧
    1 ≤ bins (fun _ => grid T m) x (q, j)}

/-- For every mesh, the tag rises by two in one interval of the grid. -/
def Twice (p : Tag) (T : Time) : Set ClockField :=
  ⋂ m : ℕ, ⋃ j ∈ Finset.range (m + 1), {x | 2 ≤ bins (fun _ => grid T m) x (p, j)}

lemma bin_meas (τ : Tag → ℕ → Time) (q : Tag × ℕ) : Measurable fun x : ClockField => bins τ x q :=
  (measurable_pi_apply q).comp (bins_meas τ)

lemma tie_meas (p q : Tag) (T : Time) : MeasurableSet (Tie p q T) :=
  MeasurableSet.iInter fun _ => Finset.measurableSet_biUnion _ fun j _ =>
    (measurableSet_le measurable_const (bin_meas _ (p, j))).inter
      (measurableSet_le measurable_const (bin_meas _ (q, j)))

lemma twice_meas (p : Tag) (T : Time) : MeasurableSet (Twice p T) :=
  MeasurableSet.iInter fun _ => Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_le measurable_const (bin_meas _ (p, j))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

omit [IsProbabilityMeasure P] in
lemma null_of_bound {s : Set Ω} {C : Time}
    (h : ∀ m : ℕ, P s ≤ (m + 1 : ℕ) * ((C / (m + 1) : Time) : ℝ≥0∞) ^ 2) : P s = 0 := by
  have e : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞) * ((C / (m + 1) : Time) : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal ((C : ℝ) ^ 2 * (1 / ((m : ℝ) + 1))) := by
    intro m
    rw [← ENNReal.ofReal_coe_nnreal (p := C / (m + 1)), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have t := ENNReal.tendsto_ofReal
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((C : ℝ) ^ 2))
  rw [mul_zero, ENNReal.ofReal_zero] at t
  exact le_antisymm (ge_of_tendsto' t fun m => (h m).trans_eq (e m)) zero_le

/-- Two different tags never rise together: the event is null. -/
lemma tie_null (h : MarkedClocks α P N B) {p q : Tag} (hpq : p ≠ q) (T : Time) :
    P {ω | clocksOf N B ω ∈ Tie p q T} = 0 := by
  refine null_of_bound (C := T) fun m => ?_
  have τm : ∀ r : Tag, Monotone ((fun _ => grid T m : Tag → ℕ → Time) r) := fun _ => grid_mono T m
  have one : ∀ (r : Tag) (j : ℕ), P ((fun ω => bins (fun _ => grid T m) (clocksOf N B ω) (r, j)) ⁻¹'
      {c | 1 ≤ c}) ≤ ((T / (m + 1) : Time) : ℝ≥0∞) := by
    intro r j
    have l := bins_law h τm (r, j)
    rw [← Measure.map_apply_of_aemeasurable l.aemeasurable .of_discrete, l.map_eq]
    refine (poisson_one _).trans (ENNReal.coe_le_coe.mpr ?_)
    simp only
    rw [grid_step]
    exact mul_le_of_le_one_left' (intensity_le α _)
  have cell : ∀ j, P {ω | 1 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (p, j) ∧
      1 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (q, j)} ≤
      ((T / (m + 1) : Time) : ℝ≥0∞) ^ 2 := by
    intro j
    have ind := (bins_indep h τm).indepFun
      (show ((p, j) : Tag × ℕ) ≠ (q, j) from fun e => hpq (congrArg Prod.fst e))
    have e := ind.measure_inter_preimage_eq_mul {c : ℕ | 1 ≤ c} {c : ℕ | 1 ≤ c}
      .of_discrete .of_discrete
    rw [pow_two]
    exact (le_of_eq e).trans (mul_le_mul' (one p j) (one q j))
  calc P {ω | clocksOf N B ω ∈ Tie p q T}
      ≤ P (⋃ j ∈ Finset.range (m + 1), {ω | 1 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (p, j) ∧
          1 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (q, j)}) := by
        refine measure_mono fun ω hω => ?_
        have := Set.mem_iInter.mp hω m
        simpa using this
    _ ≤ ∑ j ∈ Finset.range (m + 1), ((T / (m + 1) : Time) : ℝ≥0∞) ^ 2 :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => cell j)
    _ = (m + 1 : ℕ) * ((T / (m + 1) : Time) : ℝ≥0∞) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A tag never rises by two at once: the event is null. -/
lemma twice_null (h : MarkedClocks α P N B) (p : Tag) (T : Time) :
    P {ω | clocksOf N B ω ∈ Twice p T} = 0 := by
  refine null_of_bound (C := T) fun m => ?_
  have τm : ∀ r : Tag, Monotone ((fun _ => grid T m : Tag → ℕ → Time) r) := fun _ => grid_mono T m
  have cell : ∀ j, P {ω | 2 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (p, j)} ≤
      ((T / (m + 1) : Time) : ℝ≥0∞) ^ 2 := by
    intro j
    have l := bins_law h τm (p, j)
    have e : {ω | 2 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (p, j)} =
        (fun ω => bins (fun _ => grid T m) (clocksOf N B ω) (p, j)) ⁻¹' {c | 2 ≤ c} := rfl
    rw [e, ← Measure.map_apply_of_aemeasurable l.aemeasurable .of_discrete, l.map_eq]
    refine (poisson_two _).trans (pow_le_pow_left (ENNReal.coe_le_coe.mpr ?_) 2)
    simp only
    rw [grid_step]
    exact mul_le_of_le_one_left' (intensity_le α _)
  calc P {ω | clocksOf N B ω ∈ Twice p T}
      ≤ P (⋃ j ∈ Finset.range (m + 1),
          {ω | 2 ≤ bins (fun _ => grid T m) (clocksOf N B ω) (p, j)}) := by
        refine measure_mono fun ω hω => ?_
        have := Set.mem_iInter.mp hω m
        simpa using this
    _ ≤ ∑ j ∈ Finset.range (m + 1), ((T / (m + 1) : Time) : ℝ≥0∞) ^ 2 :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => cell j)
    _ = (m + 1 : ℕ) * ((T / (m + 1) : Time) : ℝ≥0∞) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end TetrominoDeposition.Cell.Extra
