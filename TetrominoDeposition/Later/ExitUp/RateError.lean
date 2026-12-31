/-
Le Chen. The variance rate of the Brownian model is 1 + 2 a s with an error of at most 32
s² up to s = 1/400. Book, Chapter 12. In place of the mean number of paths the proof uses the
raw second moment, and in place of the sign of the mean the inequality 2 √s |x| ≤ x² + s.
-/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget
public import TetrominoDeposition.Later.ExitUp.ThreeSites

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover

open Graphical (Counts Time)

namespace RateError

open Mix (flat noiseStep BrownianClocks)

/-- The square of the maximum against the three squares. -/
lemma max_sq_le (x a b : ℝ) : max x (max a b) ^ 2 ≤ x ^ 2 + a ^ 2 + b ^ 2 := by
  have := Mix.ring_upper (r := 0) x a b
  simpa using this

/-- The numerical part. Here q is the chance of no ring, S the raw second moment, m the mean of
the middle height, k the mean gain of the maximum, A the mean gain of the square. -/
lemma numbers {t q c S m k A : ℝ} (h0 : 0 < t) (ht : t ≤ 1 / 20) (q0 : 1 - 3 * t ^ 2 ≤ q)
    (q1 : q ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hS : S ≤ t ^ 2 + 2 * t ^ 4)
    (A0 : q * (t ^ 2 * c) - (S - q * t ^ 2) ≤ A) (A1 : A ≤ q * (t ^ 2 * c) + 2 * (S - q * t ^ 2))
    (m0 : 2 * t * |m| ≤ S - q * t ^ 2 + t ^ 2 * (1 - q)) (k0 : 0 ≤ k)
    (k1 : 4 * t * k ≤ 3 * S + 4 * t ^ 2 + 4 * t * |m|) :
    |A - 2 * m * k - c * t ^ 2| ≤ 32 * t ^ 4 := by
  have t2 : 0 < t ^ 2 := by positivity
  have t4 : 0 < t ^ 4 := by positivity
  have small : t ^ 4 ≤ 1 / 400 * t ^ 2 := by
    have h := pow_le_pow_left₀ h0.le ht 2
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ (1 / 20) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right h t2.le
      _ = _ := by norm_num
  have hq : t ^ 2 * (1 - q) ≤ 3 * t ^ 4 := by
    calc _ ≤ t ^ 2 * (3 * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) t2.le
      _ = _ := by ring
  have hq0 : 0 ≤ t ^ 2 * (1 - q) := mul_nonneg t2.le (by linarith)
  have e : S - q * t ^ 2 ≤ 5 * t ^ 4 := by linarith
  have hm : 2 * t * |m| ≤ 8 * t ^ 4 := by linarith
  have hm' : |m| ≤ 4 * t ^ 3 := by
    refine le_of_mul_le_mul_left (hm.trans (le_of_eq ?_)) (by positivity : 0 < 2 * t)
    ring
  have hk : k ≤ 2 * t := by
    have : 4 * t * k ≤ 8 * t ^ 2 := by linarith
    refine le_of_mul_le_mul_left (this.trans (le_of_eq ?_)) (by positivity : 0 < 4 * t)
    ring
  have hmk : |2 * m * k| ≤ 16 * t ^ 4 := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg k0]
    calc 2 * |m| * k ≤ 2 * (4 * t ^ 3) * (2 * t) := by gcongr
      _ = _ := by ring
  have hc : t ^ 2 * (1 - q) * c ≤ 3 * t ^ 4 :=
    (mul_le_of_le_one_right hq0 c1).trans hq
  have hc0 : 0 ≤ t ^ 2 * (1 - q) * c := mul_nonneg hq0 c0
  have ec : c * t ^ 2 = q * (t ^ 2 * c) + t ^ 2 * (1 - q) * c := by ring
  rw [abs_le] at hmk ⊢
  rw [ec]
  constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Mix.Noise}

/-- The bound at a positive time. -/
theorem rate_error (hg : Parts.GaussianMaximum) (h : BrownianClocks P N W) {s : Time}
    (hs : 0 < s) (hs' : (s : ℝ) ≤ 1 / 400) :
    |Parts.brownianRate P N W s - 1 - 2 * Parts.exitSlope * s| ≤ 32 * (s : ℝ) ^ 2 := by
  obtain ⟨gi, gv⟩ := hg
  have hc := centred h
  have s0 : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  set t := √(s : ℝ) with htdef
  have t0 : 0 < t := Real.sqrt_pos.2 s0
  have ts : t ^ 2 = s := Real.sq_sqrt s0.le
  have t20 : t ≤ 1 / 20 := by
    rw [htdef, Real.sqrt_le_left (by norm_num)]
    linarith
  set c := Real.sqrt 3 / (2 * Real.pi) with hcdef
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    have : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith [Real.two_le_pi]
  set X : ℤ → Ω → ℝ := fun i => flat 0 N W i s with hX
  set G : ℤ → Ω → ℝ := fun i => noiseStep W i 0 s with hG
  set J : Ω → ℝ := fun ω => still (N ω) s with hJ
  set M : Ω → ℝ := fun ω => max (X 0 ω) (max (X (-1) ω) (X 1 ω)) with hM
  set q := ∫ ω, J ω ∂P with hq
  set S := (Real.exp (2 * s) - 1) / 2 with hS
  obtain ⟨q0, q1⟩ := still_mean h s
  have LX (i : ℤ) : MemLp (X i) 2 P := Mix.flat_square hc le_rfl zero_le_one i s
  have LM : MemLp M 2 P := (LX 0).sup ((LX (-1)).sup (LX 1))
  have hX2 (i : ℤ) : Mean P (fun ω => X i ω ^ 2) (∫ ω, X i ω ^ 2 ∂P) := ⟨(LX i).integrable_sq, rfl⟩
  have bX (i : ℤ) : (∫ ω, X i ω ^ 2 ∂P) ≤ S := second_le h i hs
  have hM2 : Mean P (fun ω => M ω ^ 2) (∫ ω, M ω ^ 2 ∂P) := ⟨LM.integrable_sq, rfl⟩
  have hX1 : Mean P (X 0) (∫ ω, X 0 ω ∂P) := ⟨(LX 0).integrable one_le_two, rfl⟩
  have hM1 : Mean P M (∫ ω, M ω ∂P) := ⟨LM.integrable one_le_two, rfl⟩
  have hJ1 : Mean P J q := ⟨still_int h s, rfl⟩
  -- the noise
  have G2 (i : ℤ) : Mean P (fun ω => J ω * G i ω ^ 2) (q * s) := by
    refine still_times h s (K := fun w => (w i s - w i 0) ^ 2) (by fun_prop)
      ⟨(hc.square i 0 s (zero_le (a := s))).integrable_sq, ?_⟩
    have := hc.second i 0 s (zero_le (a := s))
    simpa using this
  have G1 : Mean P (fun ω => J ω * G 0 ω) (q * 0) :=
    still_times h s (K := fun w => w 0 s - w 0 0) (by fun_prop)
      ⟨(hc.square 0 0 s (zero_le (a := s))).integrable one_le_two, hc.mean 0 0 s (zero_le (a := s))⟩
  have GM : Mean P (fun ω => J ω * max (G 0 ω) (max (G (-1) ω) (G 1 ω)) ^ 2)
      (q * (s * (c + 1))) := by
    refine still_times h s
      (K := fun w => max (w 0 s - w 0 0) (max (w (-1) s - w (-1) 0) (w 1 s - w 1 0)) ^ 2)
      (by fun_prop) ?_
    let F : ℝ × ℝ × ℝ → ℝ := fun p => max p.1 (max p.2.1 p.2.2) ^ 2
    have mF : Measurable F := by fun_prop
    have mU : AEMeasurable (fun ω => units s (W ω)) P :=
      ((units_meas s).comp h.2.1).aemeasurable
    have law := units_law h hs
    have iF : Integrable F (P.map fun ω => units s (W ω)) := by rw [law]; exact gi
    have vF : (∫ ω, F (units s (W ω)) ∂P) = c + 1 := by
      rw [← integral_map mU mF.aestronglyMeasurable, law]
      linarith
    have base := (show Mean P (fun ω => F (units s (W ω))) (c + 1) from
      ⟨iF.comp_aemeasurable mU, vF⟩).mul s
    suffices e : ∀ ω, (s : ℝ) * F (units s (W ω)) =
        max (W ω 0 s - W ω 0 0) (max (W ω (-1) s - W ω (-1) 0) (W ω 1 s - W ω 1 0)) ^ 2 from
      ⟨base.1.congr (ae_of_all _ e),
        (integral_congr_ae (ae_of_all _ fun ω => (e ω).symm)).trans base.2⟩
    intro ω
    dsimp only [F, units]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.2 t0.le), ← mul_max_of_nonneg _ _ (inv_nonneg.2 t0.le),
      mul_pow, inv_pow, ts, mul_inv_cancel_left₀ s0.ne']
  -- the comparison
  have eq : ∀ᵐ ω ∂P, J ω = 0 ∨
      J ω = 1 ∧ X (-1) ω = G (-1) ω ∧ X 0 ω = G 0 ω ∧ X 1 ω = G 1 ω := by
    filter_upwards [still_flat h s] with ω hω
    rcases still_cases (N ω) s with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e, hω e⟩
  have dA := hM2.sub (hX2 0)
  have A1 := dA.le (((GM.sub (G2 0)).add ((hX2 (-1)).sub (G2 (-1)))).add ((hX2 1).sub (G2 1))) (by
    filter_upwards [eq] with ω hω
    have := max_sq_le (X 0 ω) (X (-1) ω) (X 1 ω)
    rcases hω with e | ⟨e, e1, e2, e3⟩
    · simp only [e]; linarith
    · simp only [e, hM, ← e1, ← e2, ← e3]; linarith)
  have A0 := ((GM.sub (G2 0)).sub ((hX2 0).sub (G2 0))).le dA (by
    filter_upwards [eq] with ω hω
    have := sq_nonneg (M ω)
    rcases hω with e | ⟨e, e1, e2, e3⟩
    · simp only [e]; linarith
    · simp only [e, hM, ← e1, ← e2, ← e3]; linarith)
  have mean (σ : ℝ) (hσ : σ ^ 2 = 1) :
      2 * t * (σ * ∫ ω, X 0 ω ∂P) ≤ ((∫ ω, X 0 ω ^ 2 ∂P) - q * s) + s * (1 - q) := by
    have := ((hX1.mul σ).mul (2 * t)).le
      (((G1.mul (2 * t * σ)).add ((hX2 0).sub (G2 0))).add (((Mean.const 1).sub hJ1).mul s)) (by
        filter_upwards [eq] with ω hω
        rcases hω with e | ⟨e, -, e2, -⟩
        · simp only [e]
          have hσ2 : (σ * X 0 ω) ^ 2 = X 0 ω ^ 2 := by rw [mul_pow, hσ, one_mul]
          nlinarith [sq_nonneg (σ * X 0 ω - t)]
        · simp only [e, ← e2]; linarith)
    linarith
  have m0 : 2 * t * |∫ ω, X 0 ω ∂P| ≤ S - q * t ^ 2 + t ^ 2 * (1 - q) := by
    rw [ts]
    have p1 := mean 1 (by norm_num)
    have p2 := mean (-1) (by norm_num)
    have := bX 0
    rcases abs_cases (∫ ω, X 0 ω ∂P) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have k0 : (∫ ω, X 0 ω ∂P) ≤ ∫ ω, M ω ∂P := hX1.le hM1 (ae_of_all _ fun ω => le_max_left _ _)
  have k1 := (hM1.mul (4 * t)).le ((((hX2 0).add (hX2 (-1))).add (hX2 1)).add (Mean.const (4 * s)))
    (ae_of_all _ fun ω => by
      have := max_sq_le (X 0 ω) (X (-1) ω) (X 1 ω)
      change 4 * t * M ω ≤ _
      change M ω ^ 2 ≤ _ at this
      dsimp only
      nlinarith [sq_nonneg (M ω - 2 * t)])
  have hS' : S ≤ t ^ 2 + 2 * t ^ 4 := by
    have e4 : t ^ 4 = (s : ℝ) ^ 2 := by rw [← ts]; ring
    have b := Real.abs_exp_sub_one_sub_id_le (x := 2 * (s : ℝ))
      (by rw [abs_of_pos (by linarith)]; linarith)
    have := (abs_le.1 b).2
    rw [e4, ts, hS]
    linarith
  have ha : 2 * Parts.exitSlope = c := by unfold Parts.exitSlope; rw [hcdef]; ring
  have fin := numbers (A := (∫ ω, M ω ^ 2 ∂P) - ∫ ω, X 0 ω ^ 2 ∂P)
    (m := ∫ ω, X 0 ω ∂P) (k := (∫ ω, M ω ∂P) - ∫ ω, X 0 ω ∂P) t0 t20 (by rw [ts]; exact q0) q1 c0 c1
    hS' (by rw [ts]; linarith [bX 0]) (by rw [ts]; linarith [bX (-1), bX 1]) m0 (by linarith)
    (by
      rw [ts]
      have := neg_abs_le (∫ ω, X 0 ω ∂P)
      have : -(4 * t * |∫ ω, X 0 ω ∂P|) ≤ 4 * t * ∫ ω, X 0 ω ∂P := by nlinarith
      linarith [bX 0, bX (-1), bX 1])
  have val : Parts.brownianRate P N W s = 1 + ((∫ ω, M ω ^ 2 ∂P) - ∫ ω, X 0 ω ^ 2 ∂P) -
      2 * (∫ ω, X 0 ω ∂P) * ((∫ ω, M ω ∂P) - ∫ ω, X 0 ω ∂P) := by
    rw [← dA.2, ← (hM1.sub hX1).2]
    rfl
  rw [val, ha]
  have e4 : t ^ 4 = (s : ℝ) ^ 2 := by rw [← ts]; ring
  rw [ts, e4] at fin
  convert fin using 2
  ring

/-- At time zero all heights are zero and the rate is one. -/
lemma rate_zero (h : BrownianClocks P N W) : Parts.brownianRate P N W 0 = 1 := by
  have z (i : ℤ) := Mix.flat_zero (r := 0) (centred h).toStickyNoise i
  have e1 : (∫ ω, flat 0 N W 0 0 ω ∂P) = 0 := by
    rw [integral_congr_ae (z 0)]; simp
  have e2 : (∫ ω, max (flat 0 N W 0 0 ω) (max (flat 0 N W (-1) 0 ω) (flat 0 N W 1 0 ω)) ^ 2 -
      flat 0 N W 0 0 ω ^ 2 ∂P) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
    filter_upwards [z 0, z (-1), z 1] with ω a b c
    simp [a, b, c]
  unfold Parts.brownianRate
  dsimp only
  rw [e2, e1]
  ring

end RateError

/-- **X2e.** The error of the Brownian variance rate. -/
theorem errorFromGaussian.{u} : Parts.ErrorFromGaussian.{u} := by
  intro hg Ω _ P _ N W h s hs
  rcases eq_or_ne s 0 with rfl | h0
  · rw [RateError.rate_zero h]; simp
  · have : (s : ℝ) ≤ (Parts.exitWindow : Time) := NNReal.coe_le_coe.2 hs.2
    refine RateError.rate_error hg h (pos_iff_ne_zero.2 h0) (this.trans (le_of_eq ?_))
    unfold Parts.exitWindow
    push_cast
    rfl

end TetrominoDeposition.Later.Crossover
