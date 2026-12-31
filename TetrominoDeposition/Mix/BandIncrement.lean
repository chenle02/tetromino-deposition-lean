/-
Le Chen. Proof of L:exit-band, tenth part: the two inequalities for one
short step, uniform over the sites. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.BandStep

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v r : ℝ}

/-- The model of the step from s to t at x. -/
def stepModel (r : ℝ) (N : Ω → Counts) (W : Ω → Noise) (x : ℤ) (s t : Time) : Ω → ℝ :=
  model r (flat r N W x s) (flat r N W (x-1) s) (flat r N W (x+1) s)
    (rang N x s t) (noiseStep W x s t)

/-- The height that a ring gives. -/
def stepTop (r : ℝ) (N : Ω → Counts) (W : Ω → Noise) (x : ℤ) (s : Time) : Ω → ℝ :=
  ringed r (flat r N W x s) (flat r N W (x-1) s) (flat r N W (x+1) s)

omit [MeasurableSpace Ω] in
lemma cover_bounds (hr : 0 ≤ r) (hr' : r ≤ 1) {c C : ℝ} (hc : |c| ≤ C) (x : ℤ) (s t : Time)
    (ω : Ω) :
    |flat r N W x t ω - c| ≤ cover r N W C x s t ω ∧
    |stepModel r N W x s t ω - c| ≤ cover r N W C x s t ω ∧
    |stepTop r N W x s ω - c| + |noiseStep W x s t ω| ≤ cover r N W C x s t ω ∧
    |flat r N W x s ω - c| ≤ cover r N W C x s t ω ∧
    |stepTop r N W x s ω - flat r N W x s ω| ≤ 2 * cover r N W C x s t ω := by
  have hR := raised_abs r (flat r N W x s) (flat r N W (x-1) s) (flat r N W (x+1) s) ω
  change |stepTop r N W x s ω| ≤ _ at hR
  rw [abs_of_nonneg hr] at hR
  have p1 := abs_nonneg (flat r N W x s ω)
  have p2 := abs_nonneg (flat r N W (x-1) s ω)
  have p3 := abs_nonneg (flat r N W (x+1) s ω)
  have p4 := abs_nonneg (noiseStep W x s t ω)
  have p5 := abs_nonneg (flat r N W x t ω)
  have p6 := abs_nonneg c
  have q1 := abs_sub (flat r N W x t ω) c
  have q2 := abs_sub (stepTop r N W x s ω) c
  have q3 := abs_sub (flat r N W x s ω) c
  have q4 := abs_sub (stepTop r N W x s ω) (flat r N W x s ω)
  have hG : |stepModel r N W x s t ω - c| ≤ cover r N W C x s t ω := by
    have e : stepModel r N W x s t ω = flat r N W x s ω + noiseStep W x s t ω +
        rang N x s t ω * (stepTop r N W x s ω - flat r N W x s ω) := rfl
    rw [e]
    unfold rang cover
    split_ifs
    · have := abs_add_le (flat r N W x s ω - c) (noiseStep W x s t ω)
      rw [show flat r N W x s ω + noiseStep W x s t ω + 0 * (stepTop r N W x s ω -
        flat r N W x s ω) - c = (flat r N W x s ω - c) + noiseStep W x s t ω by ring]
      linarith
    · have := abs_add_le (stepTop r N W x s ω - c) (noiseStep W x s t ω)
      rw [show flat r N W x s ω + noiseStep W x s t ω + 1 * (stepTop r N W x s ω -
        flat r N W x s ω) - c = (stepTop r N W x s ω - c) + noiseStep W x s t ω by ring]
      linarith
  refine ⟨?_, hG, ?_, ?_, ?_⟩ <;> unfold cover <;> linarith

lemma abs_integral_cover (h : CentredNoise v P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) {C : ℝ}
    (x : ℤ) {s t T : Time} (hst : s ≤ t) (htT : t ≤ T) {k : ℝ} (hk : 0 ≤ k) {f : Ω → ℝ}
    (hf : ∀ ω, |f ω| ≤ k * cover r N W C x s t ω) :
    |∫ ω, f ω ∂P| ≤ k * coverBound C T := by
  obtain ⟨i, b⟩ := cover_exp h hr hr' C x hst htT
  calc |∫ ω, f ω ∂P| ≤ ∫ ω, k * Real.exp (3 * cover r N W C x s t ω) ∂P := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i.const_mul k) (ae_of_all _ fun ω => ?_)
        refine (hf ω).trans (mul_le_mul_of_nonneg_left ?_ hk)
        have e := Real.add_one_le_exp (3 * cover r N W C x s t ω)
        rcases le_total 0 (cover r N W C x s t ω) with q | q
        · linarith
        · linarith [Real.exp_pos (3 * cover r N W C x s t ω)]
    _ = k * ∫ ω, Real.exp (3 * cover r N W C x s t ω) ∂P := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left b hk

/-- The true height and the model have the same square up to a small part of the step. -/
theorem step_square (h : CentredNoise v P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (T : Time) (C : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ d : Time, 0 < d → (d : ℝ) ≤ δ₀ → ∀ s, s + d ≤ T → ∀ (x : ℤ) (c : ℝ),
      |c| ≤ C → MemLp (flat r N W x (s+d)) 2 P ∧
        |(∫ ω, (flat r N W x (s+d) ω - c) ^ 2 ∂P) -
          ∫ ω, (stepModel r N W x s (s+d) ω - c) ^ 2 ∂P| ≤ η * d := by
  set A := coverBound C T with hAdef
  have hA : 0 < A := by rw [hAdef]; unfold coverBound momentBound; positivity
  set e := min (1 / 4) (η / (8 * (2 * A + 1))) with hedef
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 4 * e ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (η / (8 * (2 * A + 1)))]
  have he2 : 4 * e * (2 * A + 1) ≤ η / 2 := by
    have := min_le_right (1 / 4 : ℝ) (η / (8 * (2 * A + 1)))
    calc 4 * e * (2 * A + 1) ≤ 4 * (η / (8 * (2 * A + 1))) * (2 * A + 1) := by gcongr
      _ = η / 2 := by field_simp; norm_num
  obtain ⟨L, hL⟩ := eventually_atTop.1 (small_error he A (half_pos hη))
  refine ⟨Real.exp (-(max L 1)), Real.exp_pos _, fun d hd hdL s hsT x c hc => ?_⟩
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  set l := -Real.log d with hl
  have hdl : (d : ℝ) = Real.exp (-l) := by rw [hl, neg_neg, Real.exp_log hd']
  have hlL : max L 1 ≤ l := by
    have := Real.log_le_log hd' hdL
    rw [Real.log_exp] at this
    linarith
  have l1 : 1 ≤ l := (le_max_right _ _).trans hlL
  have small := hL l ((le_max_left _ _).trans hlL)
  rw [← hdl] at small
  set m := 2 * Real.exp (d * ((l / 2) ^ 2 * Real.exp (l / 2) / 2) - l / 2 * e) with hm
  have hts : (((s + d : Time) : ℝ) - s) = d := by push_cast; ring
  obtain ⟨B, mB, pB, near⟩ := bad_event (r := r) h x s d e m fun y => by
    obtain ⟨Q, q1, q2, q3⟩ := moved_prob h (le_self_add : s ≤ s + d) y
      (show 0 < l / 2 by linarith) e
    refine ⟨Q, q1, q2, ?_⟩
    rw [hts] at q3
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) q3
  have st := step_input h x s d fun y => flat_square h hr hr' y s
  obtain ⟨iS, bS⟩ := cover_exp h hr hr' C x (le_self_add : s ≤ s + d) hsT
  obtain ⟨L2, err⟩ := square_error st (l := l) (r := r) (c := c)
    (flat_meas h.toStickyNoise r x (s+d)).aestronglyMeasurable mB (show 0 ≤ 4 * e by linarith)
    iS bS (ae_of_all _ fun ω => (cover_bounds hr hr' hc x s (s+d) ω).1)
    (ae_of_all _ fun ω => (cover_bounds hr hr' hc x s (s+d) ω).2.1) near
  refine ⟨L2, err.trans ?_⟩
  have LM := raised_square st r
  have i1 : Integrable (fun ω => |stepTop r N W x s ω - c|) P :=
    ((LM.sub (memLp_const c)).integrable one_le_two).abs
  have i2 : Integrable (fun ω => |noiseStep W x s (s+d) ω|) P := (st.LD.integrable one_le_two).abs
  have K : (∫ ω, |stepTop r N W x s ω - c| ∂P) + ∫ ω, |noiseStep W x s (s+d) ω| ∂P ≤ A := by
    rw [← integral_add i1 i2]
    have := abs_integral_cover (f := fun ω => |stepTop r N W x s ω - c| +
      |noiseStep W x s (s+d) ω|) h hr hr' x (le_self_add : s ≤ s + d) hsT zero_le_one
      (C := C) fun ω => by
        rw [abs_of_nonneg (by positivity), one_mul]
        exact (cover_bounds hr hr' hc x s (s+d) ω).2.2.1
    rw [one_mul] at this
    exact (le_abs_self _).trans this
  have K0 : 0 ≤ (∫ ω, |stepTop r N W x s ω - c| ∂P) + ∫ ω, |noiseStep W x s (s+d) ω| ∂P := by
    positivity
  have p1 : 1 - Real.exp (-(d : ℝ)) ≤ d := by linarith [Real.add_one_le_exp (-(d : ℝ))]
  have e2 : Real.exp (-(2 * l)) = d * d := by
    rw [hdl, ← Real.exp_add]; congr 1; ring
  rw [e2]
  have t1 : 4 * e * (1 - Real.exp (-(d : ℝ))) * (2 * ((∫ ω, |stepTop r N W x s ω - c| ∂P) +
      ∫ ω, |noiseStep W x s (s+d) ω| ∂P) + 4 * e) ≤ 4 * e * d * (2 * A + 1) := by gcongr
  have t2 : l ^ 2 * P.real B ≤ l ^ 2 * (3 * (d : ℝ) ^ 2 + 3 * d * m) := by gcongr
  have t3 := mul_le_mul_of_nonneg_left small hd'.le
  have t4 := mul_le_mul_of_nonneg_left he2 hd'.le
  change 4 * e * (1 - Real.exp (-(d : ℝ))) * (2 * ((∫ ω, |stepTop r N W x s ω - c| ∂P) +
      ∫ ω, |noiseStep W x s (s+d) ω| ∂P) + 4 * e) + _ + _ ≤ _
  linarith

lemma affine_mean {X : Ω → ℝ} (i : Integrable X P) (k m : ℝ) :
    Integrable (fun ω => k * X ω + m) P ∧ (∫ ω, (k * X ω + m) ∂P) = k * (∫ ω, X ω ∂P) + m := by
  refine ⟨(i.const_mul k).add (integrable_const m), ?_⟩
  rw [integral_add (i.const_mul k) (integrable_const m), integral_const_mul]
  simp

/-- The mean square about c is the variance and the square of the bias. -/
lemma square_shift {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    (∫ ω, (X ω - c) ^ 2 ∂P) = variance X P + ((∫ ω, X ω ∂P) - c) ^ 2 := by
  set μ := ∫ ω, X ω ∂P with hμ
  have i0 : Integrable (fun ω => X ω - μ) P := (hX.sub (memLp_const μ)).integrable one_le_two
  have i1 : Integrable (fun ω => (X ω - μ) ^ 2) P := (hX.sub (memLp_const μ)).integrable_sq
  have z : (∫ ω, (X ω - μ) ∂P) = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const _)]; simp [hμ]
  have e : (fun ω => (X ω - c) ^ 2) =
      fun ω => (X ω - μ) ^ 2 + (2 * (μ - c) * (X ω - μ) + (μ - c) ^ 2) := by funext ω; ring
  obtain ⟨j, q⟩ := affine_mean i0 (2 * (μ - c)) ((μ - c) ^ 2)
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable, e, integral_add i1 j, q, z,
    mul_zero, zero_add]

end TetrominoDeposition.Mix
