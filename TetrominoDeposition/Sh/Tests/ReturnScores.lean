/-
Le Chen. Chapter 20. Tilted scores at bounded depth. Adapted from
Cell.PowerReturnTops and PowerReturnChoice, using Cell.Return.scores_chosen directly.
-/
module

public import TetrominoDeposition.Sh.Tests.ReturnMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Shells Anchor CuttingPlanarity
open Function
open scoped Classical

namespace SquareReturn

variable {I : ℝ → ℝ}

open Cell.Return (loss depthOf depthOf_meas depth_moment depthConst deep_half scores_chosen
  tiltMax returnDepth)

/-- The height after m units is z and the search has depth at most K m. -/
def scoreSet (N : Ω → Counts) (K m z : ℕ) : Set Ω :=
  {ω | height N m ω = z ∧ depthOf N m ω ≤ K*m}

/-- The weight of the score z in step B. -/
def scoreProb (P : Measure Ω) (N : Ω → Counts) (K m z : ℕ) : ℝ :=
  P.real (scoreSet N K m z)

omit [IsProbabilityMeasure P] in
lemma scoreProb_nonneg (K m z : ℕ) : 0 ≤ scoreProb P N K m z := measureReal_nonneg

lemma scoreProb_le_one (K m z : ℕ) : scoreProb P N K m z ≤ 1 := measureReal_le_one

lemma scoreSet_meas (hl : AnchorLayer.{u}) (h : Clocks P N) (K m z : ℕ) :
    NullMeasurableSet (scoreSet N K m z) P :=
  ((height_meas hl h m).nullMeasurableSet_preimage (measurableSet_singleton (z:ℝ))).inter
    ((depthOf_meas (marked h) m).nullMeasurableSet_preimage (measurableSet_Iic (a := K*m)))

/-- The weight is at most a sum over the scores at small depth plus a term at
large depth. -/
lemma weight_split (h : Clocks P N) (K m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∀ᵐ ω ∂P, endWeight N θ m ω ≤
      (8*((K*m:ℕ):ℝ)+3) * ∑ z ∈ Finset.range (4*(K*m)+1),
        (scoreSet N K m z).indicator (fun _ => Real.exp (θ*z)) ω +
      8 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp ((4*t+2) * depthOf N m ω) := by
  filter_upwards [height_nat h m, weight_depth h m h0 ht] with ω ⟨z,hz,hzd⟩ hdeep
  have nn : ∀ x ∈ Finset.range (4*(K*m)+1),
      0 ≤ (scoreSet N K m x).indicator (fun _ => Real.exp (θ*x)) ω :=
    fun x _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  by_cases hd : depthOf N m ω ≤ K*m
  · have hmem : ω ∈ scoreSet N K m z := ⟨hz,hd⟩
    have hr : z ∈ Finset.range (4*(K*m)+1) := Finset.mem_range.2 (by omega)
    have one := Finset.single_le_sum nn hr
    rw [indicator_of_mem hmem] at one
    have hd' : (depthOf N m ω : ℝ) ≤ ((K*m:ℕ):ℝ) := by exact_mod_cast hd
    have a : endWeight N θ m ω ≤ (8*((K*m:ℕ):ℝ)+3) * Real.exp (θ*z) := by
      unfold endWeight
      rw [hz]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have b := mul_le_mul_of_nonneg_left one (show (0:ℝ) ≤ 8*((K*m:ℕ):ℝ)+3 by positivity)
    have c : 0 ≤ 8 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp ((4*t+2) * depthOf N m ω) := by
      positivity
    linarith
  · have hd' : ((K*m:ℕ):ℝ) ≤ depthOf N m ω := by exact_mod_cast (not_le.1 hd).le
    have a : 8 * Real.exp ((4*t+1) * depthOf N m ω) ≤
        8 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp ((4*t+2) * depthOf N m ω) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
    have b := mul_nonneg (show (0:ℝ) ≤ 8*((K*m:ℕ):ℝ)+3 by positivity) (Finset.sum_nonneg nn)
    linarith

/-- The mean of the split. -/
lemma mean_split (hl : AnchorLayer.{u}) (h : Clocks P N) (K m : ℕ) {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    ∫ ω, endWeight N θ m ω ∂P ≤
      (8*((K*m:ℕ):ℝ)+3) * ∑ z ∈ Finset.range (4*(K*m)+1), scoreProb P N K m z * Real.exp (θ*z) +
      8 * Real.exp (-((K*m:ℕ):ℝ)) * Real.exp (Real.exp (4*t+2) * (24*m)) := by
  have i₁ : ∀ z ∈ Finset.range (4*(K*m)+1), Integrable
      ((scoreSet N K m z).indicator (fun _ => Real.exp (θ*z))) P :=
    fun z _ => (integrable_const _).indicator₀ (scoreSet_meas hl h K m z)
  have s₁ := (integrable_finsetSum _ i₁).const_mul (8*((K*m:ℕ):ℝ)+3)
  obtain ⟨i₂,m₂⟩ := depth_moment (marked h) m (4*t+2)
  have s₂ := i₂.const_mul (8 * Real.exp (-((K*m:ℕ):ℝ)))
  refine (integral_mono_ae (endWeight_int hl h m h0) (s₁.add s₂) (weight_split h K m h0 ht)).trans ?_
  rw [integral_add' s₁ s₂, integral_const_mul, integral_const_mul, integral_finsetSum _ i₁]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left m₂ (by positivity))
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator₀ (scoreSet_meas hl h K m z), setIntegral_const, smul_eq_mul]
  rfl

/-- Step A. For every m ≥ 1, every θ in [0, t] and every gain y > 0 some score z
at most 4 K m has a tilted weight at least exp(m(θ(v + y) − I(y)) − E). -/
theorem top_exists (hI : AnchorRate.{u} I) (hl : AnchorLayer.{u}) (h : Clocks P N) {t : ℝ} {m : ℕ}
    (hm : 1 ≤ m) {θ y : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) (hy : 0 < y) :
    ∃ z ≤ 4*(depthConst t*m),
      Real.exp (m * (θ * (anchorSpeed P N 0 + y) - I y) - loss (depthConst t) m) ≤
        scoreProb P N (depthConst t) m z * Real.exp (θ*z) := by
  obtain ⟨K,hK⟩ : ∃ K, K = depthConst t := ⟨_,rfl⟩
  have half := deep_half t hm
  rw [← hK] at half ⊢
  have split := mean_split hl h K m h0 ht
  have one := endWeight_one hl h m h0
  have low := moment_bound hI hl h h0 hy hm
  obtain ⟨W,hW⟩ : ∃ W, W = ∫ ω, endWeight N θ m ω ∂P := ⟨_,rfl⟩
  rw [← hW] at split one low
  obtain ⟨M,hM⟩ : ∃ M, M = K*m := ⟨_,rfl⟩
  have pos₁ : (0:ℝ) < 8*(M:ℝ)+3 := by positivity
  have pos₂ : (0:ℝ) < 4*(M:ℝ)+1 := by positivity
  have sum : W / (2*(8*(M:ℝ)+3)) ≤
      ∑ z ∈ Finset.range (4*(K*m)+1), scoreProb P N K m z * Real.exp (θ*z) := by
    rw [div_le_iff₀ (by positivity)]
    rw [← hM] at split half ⊢
    linarith
  -- one term is at least the average
  obtain ⟨z,hz,hle⟩ : ∃ z ∈ Finset.range (4*(K*m)+1),
      W / (2*(8*(M:ℝ)+3)) / (4*(M:ℝ)+1) ≤ scoreProb P N K m z * Real.exp (θ*z) := by
    refine Finset.exists_le_of_sum_le ⟨0,Finset.mem_range.2 (by omega)⟩ (le_trans (le_of_eq ?_) sum)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hM]
    push_cast
    field_simp
  refine ⟨z,by have := Finset.mem_range.1 hz; omega,le_trans ?_ hle⟩
  rw [Real.exp_sub, loss, ← hM, Real.exp_log (by positivity), div_div]
  exact div_le_div_of_nonneg_right low (by positivity)

/-- Steps A and B. -/
theorem blocks_chosen (hI : AnchorRate.{u} I) (hl : AnchorLayer.{u}) (h : Clocks P N) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1/2) {m : ℕ} (hm : 1 ≤ m) (hE : loss (returnDepth I) m ≤ m) {n : ℕ}
    (hn : 4000 * (returnDepth I : ℝ) ≤ b * n) :
    ∃ s : Fin n → ℕ, (∀ j, s j ≤ 4*(returnDepth I*m) ∧
        0 < scoreProb P N (returnDepth I) m (s j)) ∧
      n * ((anchorSpeed P N 0 + b) * m) ≤ ∑ j, (s j : ℝ) ∧
      Real.exp (-(n * (m * I (1.002*b) + loss (returnDepth I) m))) ≤
        ∏ j, scoreProb P N (returnDepth I) m (s j) := by
  have hI2 : 0 ≤ I 2 := by
    have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 (zero_le_two (α := ℝ))) zero_le_two
    rwa [hI.2.1] at this
  have ht : 0 ≤ tiltMax I := by unfold tiltMax; linarith
  refine scores_chosen (t := tiltMax I) (J₂ := I 2) (scoreProb_nonneg _ _) (scoreProb_le_one _ _)
    hb hb1 hm hE hI2 le_rfl (fun θ h0 h1 => top_exists hI hl h hm h0 h1 (by linarith))
    (top_exists hI hl h hm ht le_rfl zero_lt_two) n ?_
  have := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m)
  rw [show depthConst (tiltMax I) = returnDepth I from rfl]
  push_cast
  linarith

end SquareReturn

end TetrominoDeposition.Sh.AnchorTest
