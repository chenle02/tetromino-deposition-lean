/-
Le Chen. The exponential moment. The exponential of the flat height over k
blocks of m units has mean at most the k-th power of the mean of (8D + 3) e^(θH) over one
block, where D is the depth of the search in the block: this is the interval recursion of the
base for intervals of one site. The limit of the costs along the multiples of m turns it into
E:power-mgf. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTarget
public import TetrominoDeposition.Cell.IntervalPower
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open Rate

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {I : ℝ → ℝ}

/-- The flat height at the origin after m units, as a score. -/
def height (N : Ω → Counts) (B : Ω → Bits) (m : ℕ) (ω : Ω) : ℝ :=
  scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω

/-- The depth of the search from the origin over m units. -/
def depthOf (N : Ω → Counts) (m : ℕ) (ω : Ω) : ℕ :=
  scoreDepth (N ω) 0 (initialWindow (m : Time)) .output

/-- The exponential of the height times a bound of the number of endpoints. -/
def endWeight (N : Ω → Counts) (B : Ω → Bits) (θ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (8 * (depthOf N m ω : ℝ) + 3) * Real.exp (θ * height N B m ω)

omit [MeasurableSpace Ω] in
/-- The block weight of the base for one site. -/
lemma weight_one (N : Ω → Counts) (B : Ω → Bits) (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    blockWeight N (marks ∘ B) .output 0 (θ * m) 1 m = endWeight N B θ m := by
  funext ω
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨j,hj,e⟩ := sitePeak_eq one_pos fun j : ℕ =>
    scoreFromZero N (marks ∘ B) .output 0 j (m : Time) ω
  obtain rfl : j = 0 := by omega
  have d : peakDepth (N ω) .output 1 m = depthOf N m ω := by
    simp [peakDepth, depthOf, scoreDepth, initialWindow]
  have r : (blockRadius (N ω) .output 1 m : ℝ) = 1 + 4 * (depthOf N m ω : ℝ) := by
    rw [blockRadius, d, Nat.div_one]; push_cast; ring
  change (2 * (blockRadius (N ω) .output 1 m : ℝ) + 1) * Real.exp (θ * m *
    sitePeak 1 (fun j : ℕ => scoreFromZero N (marks ∘ B) .output 0 j (m : Time) ω) / m) = _
  rw [e, r, endWeight, height]
  congr 1
  · ring
  · congr 1
    rw [Nat.cast_zero]
    field_simp

lemma height_meas (h : MarkedClocks α P N B) (m : ℕ) : AEMeasurable (height N B m) P :=
  (fromZero_int (cell_inputs h) .output 0 0 (m : Time)).aemeasurable

lemma depth_moment (h : MarkedClocks α P N B) (m : ℕ) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * depthOf N m ω)) P ∧
      (∫ ω, Real.exp (c * depthOf N m ω) ∂P) ≤ Real.exp (Real.exp c * (24 * m)) := by
  have a := (full_depth h.1 0 (initialWindow (m : Time)) .output).2.2.2.2 c
  simpa only [initialWindow, NNReal.coe_natCast, NNReal.coe_zero, sub_zero, depthOf, scoreDepth]
    using a

lemma depthOf_meas (h : MarkedClocks α P N B) (m : ℕ) : AEMeasurable (depthOf N m) P :=
  (full_depth h.1 0 (initialWindow (m : Time)) .output).2.1

/-- Almost surely the height is an integer between 0 and four times the depth. -/
lemma height_nat (h : MarkedClocks α P N B) (m : ℕ) :
    ∀ᵐ ω ∂P, ∃ z : ℕ, height N B m ω = z ∧ z ≤ 4 * depthOf N m ω := by
  filter_upwards [search_event h.1] with ω hω
  obtain ⟨p,-,e⟩ := (score_is_max (b := marks (B ω)) (z := 0) (w := initialWindow (m : Time))
    (side := .output) (u := 0) hω.1 hω.2).1
  have e' : height N B m ω = (p.2 : ℝ) := by
    refine (show height N B m ω = _ from e.symm).trans ?_
    simp [pay]
  have h0 : 0 ≤ height N B m ω := lineScore_nonneg hω.1 hω.2
  have h1 : height N B m ω ≤ 4 * (1 + |(0:ℝ)|) * (depthOf N m ω : ℝ) := score_bound hω.1 hω.2
  rw [abs_zero, add_zero, mul_one] at h1
  rw [e'] at h0 h1
  have h0' : 0 ≤ p.2 := by exact_mod_cast h0
  have h1' : p.2 ≤ 4 * (depthOf N m ω : ℤ) := by exact_mod_cast h1
  refine ⟨p.2.toNat,?_,by omega⟩
  rw [e']
  exact_mod_cast (Int.toNat_of_nonneg h0').symm

lemma eight_exp (d : ℕ) : 8 * (d:ℝ) + 3 ≤ 8 * Real.exp d := by
  linarith [Real.add_one_le_exp (d:ℝ)]

/-- The weight against the exponential of the depth. -/
lemma weight_depth (h : MarkedClocks α P N B) (m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∀ᵐ ω ∂P, endWeight N B θ m ω ≤ 8 * Real.exp ((4*t+1) * depthOf N m ω) := by
  filter_upwards [height_nat h m] with ω ⟨z,hz,hzd⟩
  have hd : (0:ℝ) ≤ depthOf N m ω := Nat.cast_nonneg _
  have hzd' : (z:ℝ) ≤ 4 * depthOf N m ω := by exact_mod_cast hzd
  have a : θ * height N B m ω ≤ 4 * t * depthOf N m ω := by
    rw [hz]
    calc θ * z ≤ t * (4 * depthOf N m ω) :=
          mul_le_mul ht hzd' (Nat.cast_nonneg _) (h0.trans ht)
      _ = 4 * t * depthOf N m ω := by ring
  calc endWeight N B θ m ω
      ≤ (8 * Real.exp (depthOf N m ω)) * Real.exp (4 * t * depthOf N m ω) :=
        mul_le_mul (eight_exp _) (Real.exp_le_exp.2 a) (Real.exp_pos _).le
          (by positivity)
    _ = 8 * Real.exp ((4*t+1) * depthOf N m ω) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

omit [MeasurableSpace Ω] in
lemma endWeight_nonneg (θ : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ endWeight N B θ m ω := by
  unfold endWeight; positivity

lemma endWeight_int (h : MarkedClocks α P N B) (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    Integrable (endWeight N B θ m) P := by
  have md : AEMeasurable (fun ω => (depthOf N m ω : ℝ)) P :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp_aemeasurable (depthOf_meas h m)
  have mw : AEMeasurable (endWeight N B θ m) P :=
    ((md.const_mul 8).add_const 3).mul
      (Real.measurable_exp.comp_aemeasurable ((height_meas h m).const_mul θ))
  refine ((depth_moment h m (4*θ+1)).1.const_mul 8).mono' mw.aestronglyMeasurable ?_
  filter_upwards [weight_depth h m h0 le_rfl] with ω hω
  rwa [Real.norm_of_nonneg (endWeight_nonneg θ m ω)]

/-- The mean weight is at least one. -/
lemma endWeight_one (h : MarkedClocks α P N B) (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) :
    1 ≤ ∫ ω, endWeight N B θ m ω ∂P := by
  have a : ∫ _ω, (1:ℝ) ∂P ≤ ∫ ω, endWeight N B θ m ω ∂P := by
    refine integral_mono_ae (integrable_const _) (endWeight_int h m h0) ?_
    filter_upwards [height_nat h m] with ω ⟨z,hz,_⟩
    have hd : (0:ℝ) ≤ depthOf N m ω := Nat.cast_nonneg _
    have he : 1 ≤ Real.exp (θ * height N B m ω) :=
      Real.one_le_exp (by rw [hz]; positivity)
    change 1 ≤ (8 * (depthOf N m ω : ℝ) + 3) * Real.exp (θ * height N B m ω)
    nlinarith
  rwa [integral_const, probReal_univ, one_smul] at a

/-- The gain event over k blocks. -/
lemma gain_moment (h : MarkedClocks α P N B) {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (y : ℝ) (k : ℕ) :
    Real.exp (θ * ((velocity P N (marks ∘ B) 0 + y) * ((k*m : ℕ) : ℝ))) *
        gainProb P N B y (k*m) ≤
      Real.exp (Real.log (∫ ω, endWeight N B θ m ω ∂P) * k) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hW := endWeight_one h m hθ.le
  have hi := cell_inputs h
  have pow := interval_power (T := m) (side := .output) (u := 0) hi (mul_pos hθ hm') one_pos
    (by rw [weight_one N B θ hm]; exact endWeight_int h m hθ.le)
    (Real.log (∫ ω, endWeight N B θ m ω ∂P))
    (by rw [weight_one N B θ hm, Real.exp_log (by linarith)]) k
  refine le_trans ?_ pow
  have int := interval_integrable hi .output 0 (θ*m) one_pos m ((k:Time)*m)
  have mark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) int
    (Real.exp (θ * ((velocity P N (marks ∘ B) 0 + y) * ((k*m : ℕ) : ℝ))))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) mark
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [search_event h.1] with ω hω hmem
  have hmem' : (velocity P N (marks ∘ B) 0 + y) * ((k*m : ℕ) : ℝ) ≤
    flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) ((k*m : ℕ) : Time) 0 := hmem
  have e := SpatialTest.run_score hω.1 (marks (B ω))
    (zero_le : (0:Time) ≤ (k:Time)*m) 0 0
  rw [zero_mul, sub_zero] at e
  rw [Nat.cast_mul (α := Time), e] at hmem'
  have col := col_le_zero (sampleScores N (marks ∘ B) ω) .output 0 ((k:Time)*m)
    (⟨0,one_pos⟩ : Fin 1)
  simp only [Nat.cast_zero] at col
  have le := hmem'.trans col
  change Real.exp _ ≤ Real.exp (θ * m * intervalMax .output 0 1 ((k:Time)*m) 0
    (sampleScores N (marks ∘ B) ω) / m)
  refine Real.exp_le_exp.2 ?_
  rw [mul_right_comm, mul_div_assoc, div_self hm'.ne', mul_one]
  exact mul_le_mul_of_nonneg_left le hθ.le

/-- E:power-mgf, for every m ≥ 1 and θ ≥ 0, with the mean weight of one block. -/
theorem moment_bound (hI : RateBasics.{u} α I) (h : MarkedClocks α P N B) {θ y : ℝ}
    (h0 : 0 ≤ θ) (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (m * (θ * (velocity P N (marks ∘ B) 0 + y) - I y)) ≤
      ∫ ω, endWeight N B θ m ω ∂P := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hW := endWeight_one h m h0
  rcases h0.eq_or_lt with rfl | hθ
  · have hI0 : 0 ≤ I y := by
      have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 hy.le) hy.le
      rwa [hI.2.1] at this
    refine le_trans (Real.exp_le_one_iff.2 ?_) hW
    rw [zero_mul, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hm'.le (neg_nonpos.2 hI0)
  obtain ⟨hpos,-,hlim⟩ := hI.1 Ω P N B h y hy
  have sub : Tendsto (fun k : ℕ => (k+1)*m) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hm)) tendsto_id
  have key : m * (θ * (velocity P N (marks ∘ B) 0 + y) - I y) ≤
      Real.log (∫ ω, endWeight N B θ m ω ∂P) := by
    refine le_of_tendsto' (((hlim.comp sub).const_sub
      (θ * (velocity P N (marks ∘ B) 0 + y))).const_mul (m:ℝ)) fun k => ?_
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    have g := hpos ((k+1)*m) (Nat.mul_pos k.succ_pos hm)
    have a := Real.log_le_log (mul_pos (Real.exp_pos _) g) (gain_moment h hθ hm y (k+1))
    rw [Real.log_mul (Real.exp_pos _).ne' g.ne', Real.log_exp, Real.log_exp] at a
    simp only [comp_apply, Rate.cost]
    generalize Real.log (gainProb P N B y ((k+1)*m)) = l at a ⊢
    push_cast at a ⊢
    have e : (m:ℝ) * (θ * (velocity P N (marks ∘ B) 0 + y) - -(l / (((k:ℝ)+1)*m))) =
        (θ * ((velocity P N (marks ∘ B) 0 + y) * (((k:ℝ)+1)*m)) + l) / ((k:ℝ)+1) := by
      field_simp
      ring
    rw [e, div_le_iff₀ hk]
    exact a
  exact (Real.le_log_iff_exp_le (by linarith)).1 key

end Return

end TetrominoDeposition.Cell
