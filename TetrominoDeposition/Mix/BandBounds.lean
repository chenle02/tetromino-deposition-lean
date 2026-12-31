/-
Le Chen. Proof of L:exit-band, eleventh part: the upper and the lower
inequality for one short step. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.BandIncrement

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {r : ℝ}

/-- The mean square about r s, the centre of the upper bound. -/
def aboutLine (P : Measure Ω) (r : ℝ) (N : Ω → Counts) (W : Ω → Noise) (x : ℤ) (s : Time) : ℝ :=
  ∫ ω, (flat r N W x s ω - r * s) ^ 2 ∂P

lemma ring_chance (d : Time) : (d : ℝ) - d ^ 2 ≤ 1 - Real.exp (-(d : ℝ)) ∧
    1 - Real.exp (-(d : ℝ)) ≤ d ∧ 0 ≤ 1 - Real.exp (-(d : ℝ)) := by
  have h0 := d.coe_nonneg
  have h1 := Real.add_one_le_exp (d : ℝ)
  have h2 := Real.add_one_le_exp (-(d : ℝ))
  have h3 : Real.exp (-(d : ℝ)) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(d : ℝ))
  have h5 : Real.exp (-(d : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith

theorem step_upper (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (T : Time)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ d : Time, 0 < d → (d : ℝ) ≤ δ₀ → ∀ s, s + d ≤ T → ∀ x : ℤ,
      aboutLine P r N W x (s+d) ≤ aboutLine P r N W x s +
        d * ((1 + η) + aboutLine P r N W (x-1) s + aboutLine P r N W (x+1) s) := by
  obtain ⟨δ₁, p1, step⟩ := step_square h hr hr' T T (half_pos hη)
  set A := coverBound T T with hAdef
  have hA : 0 < A := by rw [hAdef]; unfold coverBound momentBound; positivity
  refine ⟨min δ₁ (η / (2 * (1 + 6 * A))), lt_min p1 (by positivity), fun d hd hdd s hsT x => ?_⟩
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have small : (d : ℝ) * (1 + 6 * A) ≤ η / 2 := by
    calc (d : ℝ) * (1 + 6 * A) ≤ η / (2 * (1 + 6 * A)) * (1 + 6 * A) := by
          gcongr; exact hdd.trans (min_le_right _ _)
      _ = η / 2 := by field_simp
  have centre (u : Time) (hu : u ≤ T) : |r * u| ≤ T := by
    rw [abs_of_nonneg (by positivity)]
    have : (u : ℝ) ≤ T := NNReal.coe_le_coe.2 hu
    nlinarith [u.coe_nonneg]
  have hst : s ≤ s + d := le_self_add
  obtain ⟨-, err⟩ := step d hd (hdd.trans (min_le_left _ _)) s hsT x (r * (s+d : Time))
    (centre _ hsT)
  have L (y : ℤ) := flat_square h hr hr' y s
  have st := step_input h x s d L
  have sq := (model_square st r (r * (s+d : Time))).2
  change (∫ ω, (stepModel r N W x s (s+d) ω - r * (s+d : Time)) ^ 2 ∂P) = _ + _ +
    _ * ∫ ω, ((stepTop r N W x s ω - r * (s+d : Time)) ^ 2 -
      (flat r N W x s ω - r * (s+d : Time)) ^ 2) ∂P at sq
  set c := r * (s : ℝ) with hc
  have hc' : r * ((s+d : Time) : ℝ) = c + r * d := by push_cast; ring
  rw [hc'] at sq err
  have LM : MemLp (stepTop r N W x s) 2 P := raised_square st r
  have iq (y : ℤ) : Integrable (fun ω => (flat r N W y s ω - c) ^ 2) P :=
    ((L y).sub (memLp_const c)).integrable_sq
  have i1 : Integrable (fun ω => flat r N W x s ω - c) P :=
    ((L x).sub (memLp_const c)).integrable one_le_two
  have i2 : Integrable (fun ω => stepTop r N W x s ω - flat r N W x s ω) P :=
    (LM.sub (L x)).integrable one_le_two
  set E1 := ∫ ω, (flat r N W x s ω - c) ∂P with hE1
  set E2 := ∫ ω, (stepTop r N W x s ω - flat r N W x s ω) ∂P with hE2
  have b1 : |E1| ≤ 1 * A := abs_integral_cover h hr hr' x hst hsT zero_le_one fun ω => by
    rw [one_mul]
    exact (cover_bounds hr hr' (centre s (hst.trans hsT)) x s (s+d) ω).2.2.2.1
  have b2 : |E2| ≤ 2 * A := abs_integral_cover h hr hr' x hst hsT zero_le_two fun ω =>
    (cover_bounds hr hr' (centre s (hst.trans hsT)) x s (s+d) ω).2.2.2.2
  have first : (∫ ω, (flat r N W x s ω - (c + r * d)) ^ 2 ∂P) =
      aboutLine P r N W x s - 2 * (r * d) * E1 + (r * d) ^ 2 := by
    have e : (fun ω => (flat r N W x s ω - (c + r * d)) ^ 2) = fun ω =>
        (flat r N W x s ω - c) ^ 2 + ((-(2 * (r * d))) * (flat r N W x s ω - c) + (r * d) ^ 2) := by
      funext ω; ring
    obtain ⟨j, q⟩ := affine_mean i1 (-(2 * (r * d))) ((r * d) ^ 2)
    rw [e, integral_add (iq x) j, q]
    unfold aboutLine
    ring
  have second : (∫ ω, ((stepTop r N W x s ω - (c + r * d)) ^ 2 -
      (flat r N W x s ω - (c + r * d)) ^ 2) ∂P) ≤
      2 * r * E1 + r ^ 2 + aboutLine P r N W (x-1) s + aboutLine P r N W (x+1) s -
        2 * (r * d) * E2 := by
    have j := ((((i1.const_mul (2 * r)).add (integrable_const (r ^ 2))).add (iq (x-1))).add
      (iq (x+1))).add (i2.const_mul (-(2 * (r * d))))
    have i0 : Integrable (fun ω => (stepTop r N W x s ω - (c + r * d)) ^ 2 -
        (flat r N W x s ω - (c + r * d)) ^ 2) P :=
      (LM.sub (memLp_const _)).integrable_sq.sub ((L x).sub (memLp_const _)).integrable_sq
    refine (integral_mono i0 j fun ω => ?_).trans (le_of_eq ?_)
    · have u := ring_upper (r := r) (flat r N W x s ω - c) (flat r N W (x-1) s ω - c)
        (flat r N W (x+1) s ω - c)
      have e : max (flat r N W x s ω - c + r)
          (max (flat r N W (x-1) s ω - c) (flat r N W (x+1) s ω - c)) =
          stepTop r N W x s ω - c := by
        rw [max_sub_sub_right, sub_add_eq_add_sub, max_sub_sub_right]; rfl
      rw [e] at u
      change _ ≤ 2 * r * (flat r N W x s ω - c) + r ^ 2 + (flat r N W (x-1) s ω - c) ^ 2 +
        (flat r N W (x+1) s ω - c) ^ 2 +
        (-(2 * (r * d))) * (stepTop r N W x s ω - flat r N W x s ω)
      linarith
    · rw [integral_add' (((i1.const_mul (2 * r)).add (integrable_const (r ^ 2))).add (iq (x-1)) |>.add
        (iq (x+1))) (i2.const_mul _), integral_add' (((i1.const_mul (2 * r)).add
        (integrable_const (r ^ 2))).add (iq (x-1))) (iq (x+1)), integral_add'
        ((i1.const_mul (2 * r)).add (integrable_const (r ^ 2))) (iq (x-1)), integral_add'
        (i1.const_mul (2 * r)) (integrable_const (r ^ 2)), integral_const_mul, integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul, aboutLine]
      ring
  obtain ⟨c1, c2, c3⟩ := ring_chance d
  have goal := (abs_le.1 err).2
  rw [sq, first] at goal
  have lhs : aboutLine P r N W x (s+d) = ∫ ω, (flat r N W x (s+d) ω - (c + r * d)) ^ 2 ∂P := by
    unfold aboutLine; rw [hc']
  rw [lhs]
  have s1 : 0 ≤ aboutLine P r N W (x-1) s := integral_nonneg fun ω => sq_nonneg _
  have s2 : 0 ≤ aboutLine P r N W (x+1) s := integral_nonneg fun ω => sq_nonneg _
  set p := 1 - Real.exp (-(d : ℝ))
  have f0 := mul_le_mul_of_nonneg_left second c3
  have f1 : p * (r ^ 2 + aboutLine P r N W (x-1) s + aboutLine P r N W (x+1) s) ≤
      d * (r ^ 2 + aboutLine P r N W (x-1) s + aboutLine P r N W (x+1) s) := by gcongr
  have f2 : 2 * r * E1 * (p - d) ≤ 2 * A * d ^ 2 := by
    calc 2 * r * E1 * (p - d) ≤ |2 * r * E1 * (p - d)| := le_abs_self _
      _ = 2 * r * |E1| * (d - p) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r),
          abs_of_nonpos (by linarith : p - d ≤ 0)]; ring
      _ ≤ 2 * 1 * (1 * A) * (d : ℝ) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have f3 : p * (-(2 * (r * d) * E2)) ≤ 4 * A * d ^ 2 := by
    calc p * (-(2 * (r * d) * E2)) ≤ |p * (-(2 * (r * d) * E2))| := le_abs_self _
      _ = p * (2 * (r * d) * |E2|) := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg c3,
          abs_of_nonneg (by positivity : 0 ≤ 2 * (r * (d : ℝ)))]
      _ ≤ d * (2 * (1 * d) * (2 * A)) := by gcongr
      _ = _ := by ring
  have f4 : (r * d) ^ 2 ≤ (d : ℝ) ^ 2 := by
    calc (r * d) ^ 2 ≤ (1 * (d : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  have f5 := mul_le_mul_of_nonneg_left small hd'.le
  linarith

theorem step_lower (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (T : Time)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ d : Time, 0 < d → (d : ℝ) ≤ δ₀ → ∀ s, s + d ≤ T → ∀ x : ℤ,
      variance (flat r N W x s) P + d * ((1 - η) - variance (flat r N W x s) P) ≤
        variance (flat r N W x (s+d)) P := by
  set A := coverBound 0 T with hAdef
  obtain ⟨δ₁, p1, step⟩ := step_square h hr hr' T (1 * A) (half_pos hη)
  refine ⟨min δ₁ (min (1 / 2) (η / 6)), lt_min p1 (by positivity), fun d hd hdd s hsT x => ?_⟩
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 hd
  have d1 : (d : ℝ) ≤ 1 / 2 := (hdd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have d2 : (d : ℝ) ≤ η / 6 := (hdd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hst : s ≤ s + d := le_self_add
  set c := ∫ ω, flat r N W x (s+d) ω ∂P with hc
  have bc : |c| ≤ 1 * A := abs_integral_cover h hr hr' x hst hsT zero_le_one fun ω => by
    have := (cover_bounds (N := N) (W := W) hr hr' (abs_zero.le : |(0:ℝ)| ≤ 0) x s (s+d) ω).1
    rwa [sub_zero, ← one_mul (cover _ _ _ _ _ _ _ _)] at this
  obtain ⟨LH, err⟩ := step d hd (hdd.trans (min_le_left _ _)) s hsT x c bc
  have L (y : ℤ) := flat_square h hr hr' y s
  have st := step_input h x s d L
  have sq := (model_square st r c).2
  change (∫ ω, (stepModel r N W x s (s+d) ω - c) ^ 2 ∂P) = _ + _ +
    _ * ∫ ω, ((stepTop r N W x s ω - c) ^ 2 - (flat r N W x s ω - c) ^ 2) ∂P at sq
  have LM : MemLp (stepTop r N W x s) 2 P := raised_square st r
  have iq : Integrable (fun ω => (flat r N W x s ω - c) ^ 2) P :=
    ((L x).sub (memLp_const c)).integrable_sq
  have i1 : Integrable (fun ω => flat r N W x s ω - c) P :=
    ((L x).sub (memLp_const c)).integrable one_le_two
  set V := variance (flat r N W x s) P
  set z := (∫ ω, flat r N W x s ω ∂P) - c with hz
  have first := square_shift (L x) c
  have second : r ^ 2 + 2 * r * z - (V + z ^ 2) ≤
      ∫ ω, ((stepTop r N W x s ω - c) ^ 2 - (flat r N W x s ω - c) ^ 2) ∂P := by
    obtain ⟨j, q⟩ := affine_mean i1 (2 * r) (r ^ 2)
    have e : (∫ ω, ((2 * r * (flat r N W x s ω - c) + r ^ 2) - (flat r N W x s ω - c) ^ 2) ∂P) =
        r ^ 2 + 2 * r * z - (V + z ^ 2) := by
      rw [integral_sub j iq, q, first, integral_sub ((L x).integrable one_le_two)
        (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    rw [← e]
    refine integral_mono (j.sub iq)
      ((LM.sub (memLp_const _)).integrable_sq.sub iq) fun ω => ?_
    have u := ring_lower hr (flat r N W x s ω - c)
      (max (flat r N W (x-1) s ω - c) (flat r N W (x+1) s ω - c))
    have e : max (flat r N W x s ω - c + r)
        (max (flat r N W (x-1) s ω - c) (flat r N W (x+1) s ω - c)) =
        stepTop r N W x s ω - c := by
      rw [max_sub_sub_right, sub_add_eq_add_sub, max_sub_sub_right]; rfl
    rw [e] at u
    refine sub_le_sub_right ?_ _
    linarith
  have last := square_shift LH c
  rw [← hc, sub_self, zero_pow two_ne_zero, add_zero] at last
  obtain ⟨c1, c2, c3⟩ := ring_chance d
  have goal := (abs_le.1 err).1
  rw [sq, first, last] at goal
  have V0 : 0 ≤ V := variance_nonneg _ _
  set p := 1 - Real.exp (-(d : ℝ))
  have f0 := mul_le_mul_of_nonneg_left second c3
  have f1 : p * V ≤ d * V := by gcongr
  have r2 : r ^ 2 ≤ 1 := by nlinarith
  have f2 : r ^ 2 * d - d ^ 2 ≤ p * r ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg (d : ℝ)]
  have pp : p ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
  have f3 : -(2 * (d : ℝ) ^ 2) ≤ (1 - p) * z ^ 2 + 2 * p * r * z := by
    have g1 : 1 / 2 * z ^ 2 ≤ (1 - p) * z ^ 2 := by gcongr; linarith
    have g2 : p ^ 2 * r ^ 2 ≤ d ^ 2 * 1 := by gcongr
    nlinarith [sq_nonneg (z + 2 * p * r)]
  have f4 := mul_le_mul_of_nonneg_left d2 hd'.le
  linarith

end TetrominoDeposition.Mix
