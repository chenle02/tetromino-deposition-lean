/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Tilted scores at bounded depth.
Adapted from Cell.PowerReturnTops and PowerReturnChoice. Bar scores are quarters of integers,
Chapter 20, so the selection Cell.Return.scores_chosen is restated for them.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.Return (loss depthOf depthOf_meas depth_moment depthConst deep_half scores_exist
  tiltMax)

/-- A depth slope with room for the larger weight of the bar. -/
def barConst (t : ℝ) : ℕ := depthConst t + 1

def barDepth (I : ℝ → ℝ) : ℕ := barConst (tiltMax I)

lemma bar_half (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    16 * Real.exp (-((barConst t*m:ℕ):ℝ)) * Real.exp (Real.exp (4*t+2) * (24*m)) ≤ 1/2 := by
  have h := deep_half t hm
  have e : Real.exp (-((barConst t*m:ℕ):ℝ)) =
      Real.exp (-((depthConst t*m:ℕ):ℝ)) * Real.exp (-(m:ℝ)) := by
    rw [← Real.exp_add]; congr 1; unfold barConst; push_cast; ring
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have half : Real.exp (-(m:ℝ)) ≤ 1/2 := by
    have a := Real.add_one_le_exp (m:ℝ)
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ two_pos (by linarith)
  have nn : 0 ≤ Real.exp (-((depthConst t*m:ℕ):ℝ)) * Real.exp (Real.exp (4*t+2) * (24*m)) := by
    positivity
  rw [e]
  nlinarith

/-- Selection of block scores when each score is a quarter of an integer. The
proof of Cell.Return.scores_chosen, with the mean and the tilt rescaled by four. -/
theorem quarter_scores {M m : ℕ} {p : ℕ → ℝ} (hp : ∀ z, 0 ≤ p z) (hp1 : ∀ z, p z ≤ 1)
    {v b t E J₁ J₂ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1/2) (hm : 1 ≤ m) (hE : E ≤ m)
    (hJ : 0 ≤ J₂) (ht : J₂ + 2 ≤ t)
    (h₁ : ∀ θ : ℝ, 0 ≤ θ → θ ≤ t → ∃ z ≤ M,
      Real.exp (m * (θ * (v + 1.002*b) - J₁) - E) ≤ p z * Real.exp (θ * ((z:ℝ)/4)))
    (h₂ : ∃ z ≤ M, Real.exp (m * (t * (v + 2) - J₂) - E) ≤ p z * Real.exp (t * ((z:ℝ)/4))) :
    ∀ N : ℕ, 250 * (M:ℝ) ≤ b * m * N → ∃ s : Fin N → ℕ, (∀ j, s j ≤ M ∧ 0 < p (s j)) ∧
      N * ((v + b) * m) ≤ ∑ j, (s j : ℝ)/4 ∧
      Real.exp (-(N * (m * J₁ + E))) ≤ ∏ j, p (s j) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have ht0 : 0 ≤ t := by linarith
  have quarter (θ : ℝ) (z : ℕ) : θ * ((z:ℝ)/4) = θ/4 * z := by ring
  obtain ⟨z₂,hz₂,k₂⟩ := h₂
  rw [quarter] at k₂
  obtain ⟨θ,h0,h1,hs⟩ := scores_exist (μ := 4 * ((v + 1.001*b) * m)) (t := t/4) hp hp1
    (by linarith) ⟨z₂,hz₂,lt_of_lt_of_le (Real.exp_lt_exp.2 (by
      have a : (J₂ + 2) * m ≤ t * m := mul_le_mul_of_nonneg_right ht hm0.le
      have c : t * m * 1 ≤ t * m * (2 - 1.001*b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)) k₂⟩
  intro N hN
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := hs N
  obtain ⟨z,hzM,hz⟩ := h₁ (4*θ) (by linarith) (by linarith)
  rw [quarter,mul_div_cancel_left₀ θ four_ne_zero] at hz
  refine ⟨s,hs₁,?_,le_trans ?_ (hs₃ z hzM)⟩
  · have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have g : (N:ℝ) * ((v + b) * m) ≤ N * ((v + 1.001*b) * m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le) hN0
    rw [← Finset.sum_div]
    linarith
  · calc Real.exp (-(N * (m * J₁ + E)))
        ≤ Real.exp (N * (m * (4*θ * (v + 1.002*b) - J₁) - E) +
            -(θ * (N * (4 * ((v + 1.001*b) * m)) + M))) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hN h0
          linarith
      _ = (Real.exp (m * (4*θ * (v + 1.002*b) - J₁) - E))^N *
            Real.exp (-(θ * (N * (4 * ((v + 1.001*b) * m)) + M))) := by
          rw [Real.exp_add, Real.exp_natCast_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.exp_pos _).le hz N) (Real.exp_pos _).le

/-- The height after m units is z/4 and the search has depth at most K m. -/
def scoreSet (N : Ω → Counts) (K m z : ℕ) : Set Ω :=
  {ω | height N m ω = (z:ℝ)/4 ∧ depthOf N m ω ≤ K*m}

/-- The weight of the score z in step B. -/
def scoreProb (P : Measure Ω) (N : Ω → Counts) (K m z : ℕ) : ℝ :=
  P.real (scoreSet N K m z)

omit [IsProbabilityMeasure P] in
lemma scoreProb_nonneg (K m z : ℕ) : 0 ≤ scoreProb P N K m z := measureReal_nonneg

lemma scoreProb_le_one (K m z : ℕ) : scoreProb P N K m z ≤ 1 := measureReal_le_one

lemma scoreSet_meas (h : Clocks P N) (K m z : ℕ) :
    NullMeasurableSet (scoreSet N K m z) P :=
  ((height_meas h m).nullMeasurableSet_preimage (measurableSet_singleton ((z:ℝ)/4))).inter
    ((depthOf_meas (AnchorTest.marked h) m).nullMeasurableSet_preimage
      (measurableSet_Iic (a := K*m)))

/-- The weight is at most a sum over the scores at small depth plus a term at
large depth. -/
lemma weight_split (h : Clocks P N) (K m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∀ᵐ ω ∂P, endWeight N θ m ω ≤
      (16*((K*m:ℕ):ℝ)+3) * ∑ z ∈ Finset.range (16*(K*m)+1),
        (scoreSet N K m z).indicator (fun _ => Real.exp (θ*((z:ℝ)/4))) ω +
      16 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp ((4*t+2) * depthOf N m ω) := by
  filter_upwards [height_nat h m, weight_depth h m h0 ht] with ω ⟨z,hz,hzd⟩ hdeep
  have nn : ∀ x ∈ Finset.range (16*(K*m)+1),
      0 ≤ (scoreSet N K m x).indicator (fun _ => Real.exp (θ*((x:ℝ)/4))) ω :=
    fun x _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  by_cases hd : depthOf N m ω ≤ K*m
  · have hmem : ω ∈ scoreSet N K m z := ⟨hz,hd⟩
    have hr : z ∈ Finset.range (16*(K*m)+1) := Finset.mem_range.2 (by omega)
    have one := Finset.single_le_sum nn hr
    rw [indicator_of_mem hmem] at one
    have hd' : (depthOf N m ω : ℝ) ≤ ((K*m:ℕ):ℝ) := by exact_mod_cast hd
    have a : endWeight N θ m ω ≤ (16*((K*m:ℕ):ℝ)+3) * Real.exp (θ*((z:ℝ)/4)) := by
      unfold endWeight
      rw [hz]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have b := mul_le_mul_of_nonneg_left one (show (0:ℝ) ≤ 16*((K*m:ℕ):ℝ)+3 by positivity)
    have c : 0 ≤ 16 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp ((4*t+2) * depthOf N m ω) := by
      positivity
    linarith
  · have hd' : ((K*m:ℕ):ℝ) ≤ depthOf N m ω := by exact_mod_cast (not_le.1 hd).le
    have a : 16 * Real.exp ((4*t+1) * depthOf N m ω) ≤
        16 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp ((4*t+2) * depthOf N m ω) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
    have b := mul_nonneg (show (0:ℝ) ≤ 16*((K*m:ℕ):ℝ)+3 by positivity) (Finset.sum_nonneg nn)
    linarith

/-- The mean of the split. -/
lemma mean_split (h : Clocks P N) (K m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∫ ω, endWeight N θ m ω ∂P ≤
      (16*((K*m:ℕ):ℝ)+3) * ∑ z ∈ Finset.range (16*(K*m)+1),
        scoreProb P N K m z * Real.exp (θ*((z:ℝ)/4)) +
      16 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp (Real.exp (4*t+2) * (24*m)) := by
  have i₁ : ∀ z ∈ Finset.range (16*(K*m)+1), Integrable
      ((scoreSet N K m z).indicator (fun _ => Real.exp (θ*((z:ℝ)/4)))) P :=
    fun z _ => (integrable_const _).indicator₀ (scoreSet_meas h K m z)
  have s₁ := (integrable_finsetSum _ i₁).const_mul (16*((K*m:ℕ):ℝ)+3)
  obtain ⟨i₂,m₂⟩ := depth_moment (AnchorTest.marked h) m (4*t+2)
  have s₂ := i₂.const_mul (16 * Real.exp (-((K*m:ℕ):ℝ)))
  refine (integral_mono_ae (endWeight_int h m h0) (s₁.add s₂) (weight_split h K m h0 ht)).trans ?_
  rw [integral_add' s₁ s₂, integral_const_mul, integral_const_mul, integral_finsetSum _ i₁]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left m₂ (by positivity))
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator₀ (scoreSet_meas h K m z), setIntegral_const, smul_eq_mul]
  rfl

/-- Step A. For every m ≥ 1, every θ in [0, t] and every gain y > 0 some score z
at most 16 K m has a tilted weight at least exp(m(θ(v + y) − I(y)) − E). -/
theorem top_exists (hI : BarRate.{u} I) (h : Clocks P N) {t : ℝ} {m : ℕ}
    (hm : 1 ≤ m) {θ y : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) (hy : 0 < y) :
    ∃ z ≤ 16*(barConst t*m),
      Real.exp (m * (θ * (Growth.speed P N 0 + y) - I y) - loss (4*barConst t) m) ≤
        scoreProb P N (barConst t) m z * Real.exp (θ*((z:ℝ)/4)) := by
  obtain ⟨K,hK⟩ : ∃ K, K = barConst t := ⟨_,rfl⟩
  have half := bar_half t hm
  rw [← hK] at half ⊢
  have split := mean_split h K m h0 ht
  have one := endWeight_one h m h0
  have low := moment_bound hI h h0 hy hm
  obtain ⟨W,hW⟩ : ∃ W, W = ∫ ω, endWeight N θ m ω ∂P := ⟨_,rfl⟩
  rw [← hW] at split one low
  obtain ⟨M,hM⟩ : ∃ M, M = K*m := ⟨_,rfl⟩
  have pos₁ : (0:ℝ) < 16*(M:ℝ)+3 := by positivity
  have pos₂ : (0:ℝ) < 16*(M:ℝ)+1 := by positivity
  have sum : W / (2*(16*(M:ℝ)+3)) ≤
      ∑ z ∈ Finset.range (16*(K*m)+1), scoreProb P N K m z * Real.exp (θ*((z:ℝ)/4)) := by
    rw [div_le_iff₀ (by positivity)]
    rw [← hM] at split half ⊢
    linarith
  -- one term is at least the average
  obtain ⟨z,hz,hle⟩ : ∃ z ∈ Finset.range (16*(K*m)+1),
      W / (2*(16*(M:ℝ)+3)) / (16*(M:ℝ)+1) ≤ scoreProb P N K m z * Real.exp (θ*((z:ℝ)/4)) := by
    refine Finset.exists_le_of_sum_le ⟨0,Finset.mem_range.2 (by omega)⟩ (le_trans (le_of_eq ?_) sum)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hM]
    push_cast
    field_simp
  refine ⟨z,by have := Finset.mem_range.1 hz; omega,le_trans ?_ hle⟩
  have e : ((4*K*m : ℕ) : ℝ) = 4*M := by rw [hM]; push_cast; ring
  rw [Real.exp_sub, loss, e, Real.exp_log (by positivity), div_div]
  refine div_le_div₀ (by linarith) low (by positivity) ?_
  have h0M : (0:ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

/-- Steps A and B. -/
theorem blocks_chosen (hI : BarRate.{u} I) (h : Clocks P N) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1/2) {m : ℕ} (hm : 1 ≤ m) (hE : loss (4*barDepth I) m ≤ m) {n : ℕ}
    (hn : 4000 * (barDepth I : ℝ) ≤ b * n) :
    ∃ s : Fin n → ℕ, (∀ j, s j ≤ 16*(barDepth I*m) ∧
        0 < scoreProb P N (barDepth I) m (s j)) ∧
      n * ((Growth.speed P N 0 + b) * m) ≤ ∑ j, (s j : ℝ)/4 ∧
      Real.exp (-(n * (m * I (1.002*b) + loss (4*barDepth I) m))) ≤
        ∏ j, scoreProb P N (barDepth I) m (s j) := by
  have hI2 : 0 ≤ I 2 := by
    have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 (zero_le_two (α := ℝ))) zero_le_two
    rwa [hI.2.1] at this
  have ht : 0 ≤ tiltMax I := by unfold tiltMax; linarith
  refine quarter_scores (t := tiltMax I) (J₂ := I 2) (scoreProb_nonneg _ _) (scoreProb_le_one _ _)
    hb hb1 hm hE hI2 le_rfl (fun θ h0 h1 => top_exists hI h hm h0 h1 (by linarith))
    (top_exists hI h hm ht le_rfl zero_lt_two) n ?_
  have := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m)
  rw [show barConst (tiltMax I) = barDepth I from rfl]
  push_cast
  linarith

end Return

end TetrominoDeposition.Sh.Upright.Gain
