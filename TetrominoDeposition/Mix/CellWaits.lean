/-
Le Chen. For sticky fractions from one half on, the mean weight of a cell is at most 4/5, and
all paths from one output wait a fixed share of the time below their sticky visits, up to an
exponentially small probability: L:power-waits. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.CellMean
public import TetrominoDeposition.Cell.MeetingEstimate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {a b r s T : Time} {i j y z d : ℤ}
  {k : ℕ} {u : ℝ} {O : ParentHistory}

/-- The number of windows in a cell, and the weight of a cell with a wait. -/
def fineness : ℕ := 520000
def toll : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-Real.log 200))

lemma toll_eq : toll = ENNReal.ofReal (1/200) := by
  unfold toll
  rw [Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

lemma quiet_prob (h : MarkedClocks α P N B) (ha : (1:ℝ)/2 ≤ α) (y : ℤ) :
    P.real {ω | clocksOf N B ω (y,true) 0 = clocksOf N B ω (y,true) 1} ≤ 2/3 := by
  have hl : HasLaw (fun ω => clocksOf N B ω (y,true) 1 - clocksOf N B ω (y,true) 0)
      (poissonMeasure (intensity α true * (1-0))) P :=
    (independentStreams.2 α Ω P N B h).2.2.2.1 (y,true) 0 1 zero_le_one
  have hm : Measurable fun ω => clocksOf N B ω (y,true) 1 - clocksOf N B ω (y,true) 0 :=
    ((field_eval _ _).comp (clocks_meas h)).sub ((field_eval _ _).comp (clocks_meas h))
  have he : P.real {ω | clocksOf N B ω (y,true) 0 = clocksOf N B ω (y,true) 1} ≤
      (poissonMeasure (intensity α true * (1-0))).real {0} := by
    rw [measureReal_def,measureReal_def,← hl.map_eq,
      Measure.map_apply hm (measurableSet_singleton 0)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
    have : clocksOf N B ω (y,true) 0 = clocksOf N B ω (y,true) 1 := hω
    change clocksOf N B ω (y,true) 1 - clocksOf N B ω (y,true) 0 = 0
    omega
  refine he.trans ?_
  rw [poissonMeasure_real_singleton]
  have hi : ((intensity α true * (1-0) : Time) : ℝ) = α := by
    rw [tsub_zero,mul_one]
    rfl
  rw [hi]
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.add_one_le_exp (α:ℝ)]

lemma geometric_sites (y : ℤ) : HasSum (fun z : ℤ => ((5:ℝ)/6)^(z-y).natAbs) 11 := by
  have h₀ : HasSum (fun z : ℤ => ((5:ℝ)/6)^z.natAbs) 11 := by
    have hg : HasSum (fun n : ℕ => ((5:ℝ)/6)^n) 6 := by
      have := hasSum_geometric_of_lt_one (r:=(5:ℝ)/6) (by norm_num) (by norm_num)
      norm_num at this
      exact this
    have h₁ : HasSum (fun n : ℕ => ((5:ℝ)/6)^((n:ℤ)).natAbs) 6 := by simpa using hg
    have h₂ : HasSum (fun n : ℕ => ((5:ℝ)/6)^(-((n:ℤ)+1)).natAbs) 5 := by
      have e (n : ℕ) : (-((n:ℤ)+1)).natAbs = n+1 := by omega
      simp_rw [e,pow_succ]
      have := hg.mul_right ((5:ℝ)/6)
      rwa [show (6:ℝ)*(5/6) = 5 by norm_num] at this
    have := HasSum.of_nat_of_neg_add_one (f := fun z : ℤ => ((5:ℝ)/6)^z.natAbs) h₁ h₂
    rwa [show (6:ℝ)+5 = 11 by norm_num] at this
  exact (Equiv.subRight y).hasSum_iff (f := fun z : ℤ => ((5:ℝ)/6)^z.natAbs) |>.mpr h₀

lemma low_product {p : ℝ} {m : ℕ} (hc : p ≤ (1/200)^2) (hr : p ≤ (25/36)^m) :
    p ≤ 1/200 * (5/6)^m := by
  have h₀ : (0:ℝ) < (5/6)^m := by positivity
  have he : ((25:ℝ)/36)^m = ((5/6)^m)^2 := by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [he] at hr
  rcases le_total (1/200 : ℝ) ((5/6)^m) with h|h
  · nlinarith
  · nlinarith

/-- The mean weight of a step in one cell. -/
lemma weight_mean (h : MarkedClocks α P N B) (ha : (1:ℝ)/2 ≤ α) (y z : ℤ) :
    (∫⁻ ω, cellWeight fineness toll (clocksOf N B ω) y z ∂P) ≤
      (if z = y then ENNReal.ofReal (2/3) else 0) +
        ENNReal.ofReal (1/100 * (5/6)^(z-y).natAbs) := by
  have mx := clocks_meas h
  let S := {ω | quietIn (clocksOf N B ω) y z}
  let U := {ω | reach (total (clocksOf N B ω)) 0 1 y z}
  let C := {ω | crowdIn (total (clocksOf N B ω)) fineness y}
  have mS : MeasurableSet S := (quiet_meas y z).preimage mx
  have mU : MeasurableSet U := (reach_meas y z).preimage mx
  have mC : MeasurableSet C := (crowd_meas fineness y).preimage mx
  have hw (ω : Ω) : cellWeight fineness toll (clocksOf N B ω) y z =
      S.indicator 1 ω + ((U ∩ C).indicator 1 ω + toll * U.indicator 1 ω) := by
    unfold cellWeight
    by_cases h₁ : quietIn (clocksOf N B ω) y z <;>
    by_cases h₂ : reach (total (clocksOf N B ω)) 0 1 y z <;>
    by_cases h₃ : crowdIn (total (clocksOf N B ω)) fineness y <;>
    simp [S,U,C,indicator,h₁,h₂,h₃]
  have hn : ∀ᵐ ω ∂P, total (clocksOf N B ω) = N ω := by
    filter_upwards [regular_ae h.1] with ω hr
    funext i t
    exact (decomposition _ hr (B ω)).1 i t
  have hU : P.real U ≤ (25/36)^(z-y).natAbs := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (reach_prob h.1 y z)
    filter_upwards [hn] with ω e hω
    have hω' : reach (total (clocksOf N B ω)) 0 1 y z := hω
    rw [e] at hω'
    exact hω'
  have hC : P.real (U ∩ C) ≤ (1/200)^2 := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      ((crowd_prob h.1 (show 0 < fineness by norm_num [fineness]) y).trans ?_)
    · filter_upwards [hn] with ω e hω
      have hω' : crowdIn (total (clocksOf N B ω)) fineness y := hω.2
      rw [e] at hω'
      exact hω'
    · norm_num [fineness]
  have h₁ : P S ≤ if z = y then ENNReal.ofReal (2/3) else 0 := by
    split_ifs with e
    · refine (measure_mono fun ω hω => ?_).trans ((ENNReal.le_ofReal_iff_toReal_le
        (measure_ne_top P _) (by norm_num)).mpr (quiet_prob h ha y))
      exact hω.2
    · refine (measure_mono_null (fun ω hω => ?_) measure_empty).le
      exact e hω.1
  have h₂ : P (U ∩ C) ≤ ENNReal.ofReal (1/200 * (5/6)^(z-y).natAbs) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mpr
      (low_product hC ((measureReal_mono inter_subset_left).trans hU))
  have h₃ : toll * P U ≤ ENNReal.ofReal (1/200 * (5/6)^(z-y).natAbs) := by
    rw [toll_eq,ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _)
      (by positivity)).mpr (hU.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))) _
  simp_rw [hw]
  have m₁ : Measurable (S.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator mS
  have m₂ : Measurable ((U ∩ C).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_one.indicator (mU.inter mC)
  have m₃ : Measurable (U.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator mU
  rw [lintegral_add_left m₁,lintegral_add_left m₂,lintegral_const_mul _ m₃,
    lintegral_indicator_one mS,lintegral_indicator_one (mU.inter mC),lintegral_indicator_one mU]
  refine add_le_add h₁ ((add_le_add h₂ h₃).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The mean weight of one cell. -/
theorem cell_mean (h : MarkedClocks α P N B) (ha : (1:ℝ)/2 ≤ α) (y : ℤ) :
    (∑' z, ∫⁻ ω, cellWeight fineness toll (clocksOf N B ω) y z ∂P) ≤ ENNReal.ofReal (4/5) := by
  refine (tsum_le_tsum fun z => weight_mean h ha y z).trans ?_
  have hs := (geometric_sites y).mul_left (1/100 : ℝ)
  rw [tsum_add,tsum_ite_eq,← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    hs.summable,hs.tsum_eq,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The whole cells between r and T, counted from T. -/
def cells (r T : Time) : ℕ := ⌊T-r⌋₊

/-- The histories whose cells from the output i have too large a sum. -/
def longWalk (r T : Time) (i : ℤ) : Set ParentHistory :=
  {O | ENNReal.ofReal (Real.exp (-(((T:ℝ)-r)/20))) ≤
    walkSum fineness toll (fieldOf O.1.1 O.1.2) (T - cells r T) (cells r T) i}

/-- The time over the wait, at least. -/
def waitScale : ℝ := 20 * (Real.log 200 * fineness)

lemma waitScale_pos : 0 < waitScale := by
  have : 0 < Real.log 200 := Real.log_pos (by norm_num)
  unfold waitScale fineness
  positivity

lemma cells_base (hrt : r ≤ T) : (cells r T : Time) ≤ T - r ∧ r ≤ T - cells r T ∧
    T - (cells r T : Time) + cells r T = T := by
  have h : (cells r T : Time) ≤ T - r := Nat.floor_le bot_le
  have h' : (cells r T : Time) ≤ T := h.trans tsub_le_self
  exact ⟨h,le_tsub_of_add_le_left ((add_le_add_left h r).trans_eq (tsub_add_cancel_of_le hrt)),
    tsub_add_cancel_of_le h'⟩

lemma long_wait (ho : good O.1.1) (hrt : r ≤ T) (u : ℝ) (hO : O ∉ longWalk r T i) :
    (T:ℝ) - r ≤ waitScale * waits u r T i O := by
  obtain ⟨_,h₁,h₂⟩ := cells_base hrt
  have hv : visits u O (Ioc r (T - cells r T + cells r T)) i (readVisits u r T i O) := by
    rw [h₂]
    exact visit_word ho u r T i
  have hs := wait_sum (L:=Real.log 200) ho (show 0 < fineness by norm_num [fineness])
    (Real.log_nonneg (by norm_num)) h₁ (cells r T) h₂.le hv
  have hlt := hs.trans_lt (not_le.mp hO)
  rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _),Real.exp_lt_exp] at hlt
  change _ ≤ 20 * (Real.log 200 * fineness) * (waitLength O r T (readVisits u r T i O) : ℝ)
  linarith

lemma field_meas : Measurable fun O : ParentHistory => fieldOf O.1.1 O.1.2 :=
  Measurable.of_eval fun p => ((stream_measurable p.2).comp measurable_fst).eval

lemma longWalk_meas (r T : Time) (i : ℤ) : MeasurableSet (longWalk r T i) :=
  measurableSet_le measurable_const ((walkSum_meas _ _ _ _ _).comp field_meas)

lemma longWalk_prob (h : MarkedClocks α P N B) (R : Ω → Bits) (ha : (1:ℝ)/2 ≤ α)
    (hrt : 1 ≤ (T:ℝ) - r) (i : ℤ) :
    P.real {ω | parentRecord N B R ω ∈ longWalk r T i} ≤ Real.exp (-(((T:ℝ)-r)/20)) := by
  let c : ℝ := ((T:ℝ)-r)/20
  let W := fun ω => walkSum fineness toll (clocksOf N B ω) (T - cells r T) (cells r T) i
  have hrT : r ≤ T := NNReal.coe_le_coe.mp (by linarith)
  have hm := walk_mean h (show 0 < fineness by norm_num [fineness]) (cell_mean h ha)
    (T - cells r T) (cells r T) i
  have mW : Measurable W := (walkSum_meas _ _ _ _ _).comp (clocks_meas h)
  have hp := (mul_meas_ge_le_lintegral₀ mW.aemeasurable
    (ENNReal.ofReal (Real.exp (-c)))).trans hm
  have hn : ((T:ℝ)-r)/2 ≤ cells r T := by
    have h₁ : (T:ℝ) - r < cells r T + 1 := by
      rw [← NNReal.coe_sub hrT]
      exact_mod_cast Nat.lt_floor_add_one (T-r)
    have h₂ : (1:ℝ) ≤ cells r T := by
      have : 1 ≤ cells r T := Nat.le_floor (by
        rw [Nat.cast_one]
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_sub hrT]
        exact_mod_cast hrt)
      exact_mod_cast this
    linarith
  have hq : ((4:ℝ)/5)^cells r T ≤ Real.exp (-c) * Real.exp (-c) := by
    have h₁ : (4:ℝ)/5 ≤ Real.exp (-(1/5)) := by linarith [Real.add_one_le_exp (-(1/5) : ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h₁ _).trans ?_
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ ≤ -(((T:ℝ)-r)/20) + -(((T:ℝ)-r)/20)
    linarith
  rw [← ENNReal.ofReal_pow (by norm_num)] at hp
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)] at ht
  exact le_of_mul_le_mul_left (ht.trans hq) (Real.exp_pos _)

lemma field_slide (n : Counts) (B : Bits) (d : ℤ) :
    fieldOf (shift d n) (fun p => B (p.1+d,p.2)) = slideField d (fieldOf n B) := by
  funext p t
  rfl

lemma longWalk_slide (O : ParentHistory) (r T : Time) (i : ℤ) :
    O ∈ longWalk r T i ↔ moveHistory i O ∈ longWalk r T 0 := by
  have h : fieldOf (moveHistory i O).1.1 (moveHistory i O).1.2 =
      slideField i (fieldOf O.1.1 O.1.2) := field_slide _ _ _
  unfold longWalk
  rw [mem_ofPred_eq,mem_ofPred_eq,h,walkSum_slide,zero_add]

/-- The cost of the bad paths in the meeting estimate. -/
theorem longWalk_cost (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : (1:ℝ)/2 ≤ α) (hrt : 1 ≤ (T:ℝ) - r) (u : ℝ) (Λ : Finset ℤ) :
    (∫ ω, markedCost u r T Λ (longWalk r T) (parentRecord N B R ω) ∂P) ≤
      Real.exp (-(((T:ℝ)-r)/20)) :=
  (markedCost_mean h hr u r T Λ (longWalk_meas r T)
    (fun i => Eventually.of_forall fun _ => longWalk_slide _ r T i)).trans
      (longWalk_prob h R ha hrt 0)

end TetrominoDeposition.Mix
