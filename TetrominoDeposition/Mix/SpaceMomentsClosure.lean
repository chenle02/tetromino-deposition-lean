/-
Le Chen. L:mix-a5, the moments of the spatial increments with constants
that do not depend on the fraction. The weights of `SpaceWeights` give the growth of every
even moment, and the first bond starts it. Book, Chapter 19 (E:mix-6).
-/
module

public import TetrominoDeposition.Mix.SpaceWeights
public import TetrominoDeposition.Mix.SpaceFirst
public import TetrominoDeposition.Cell.FlatIncrementsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell Cell.Competition Cell.FlatIncrements

universe v

/-- A series of nonnegative reals from its bound in the extended nonnegative reals. -/
lemma real_series {g : ℤ → ℝ} {M : ℝ} (hg : ∀ a, 0 ≤ g a) (hM : 0 ≤ M)
    (h : ∑' a, ENNReal.ofReal (g a) ≤ ENNReal.ofReal M) : Summable g ∧ ∑' a, g a ≤ M := by
  have fin (F : Finset ℤ) : ∑ a ∈ F, g a ≤ M := by
    refine (ENNReal.ofReal_le_ofReal_iff hM).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => hg a]
    exact (sum_le_tsum F).trans h
  exact ⟨summable_of_sum_le hg fin,Real.tsum_le_of_sum_le hg fin⟩

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ} {m : ℕ}

lemma gap_pow_int (hT : X.α ≤ T) (m q : ℕ) :
    Integrable (fun ω => |priceGap X T m ω| ^ q) X.law := by
  refine (gap_int X hT m q).mono' ((continuous_abs.measurable.comp_aemeasurable
    (gap_meas X hT m)).pow_const q).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) q

/-- An even moment in sticky units. -/
lemma gap_even (T : ℝ) (m j : ℕ) : ∫ ω, |priceGap X T m ω| ^ (2*j) ∂X.law =
    X.d ^ (2*j) * flatMoment X.law X.N X.B (X.physical T) m (2*j) := by
  unfold flatMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  rw [Even.pow_abs (even_two_mul j), gap_diff, mul_pow]
  rfl

/-- The identity for the growth of an even moment, in sticky units. -/
lemma even_growth (hm : 1 ≤ m) (T : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun a : ℤ => curvature (2*j) a *
        (X.d ^ (2*j-1) * (priceExcess X T (m+1) a - priceExcess X T m a)))
      (∫ ω, |priceGap X T (m+1) ω| ^ (2*j) ∂X.law - ∫ ω, |priceGap X T m ω| ^ (2*j) ∂X.law) := by
  have h := (((priceMoments.{v}).2 X.α S X.law X.N X.B X.clocks (X.physical T) (m:ℤ)
    (by exact_mod_cast hm)).2.2.2.2 (2*j) (even_two_mul j) (by omega)).mul_left (X.d ^ (2*j))
  rw [gap_even, gap_even, ← mul_sub, show ((m+1 : ℕ) : ℤ) = (m:ℤ) + 1 by push_cast; rfl]
  have e : X.d ^ (2*j) = X.d ^ (2*j-1) * X.d := by rw [← pow_succ]; congr 1; omega
  convert h using 2 with a
  · rw [excess_scale, excess_scale, e]
    change _ = _ * (_ * (FlatIncrements.excess X.law X.N X.B (X.physical T) (m+1) a -
      FlatIncrements.excess X.law X.N X.B (X.physical T) m a))
    ring

/-- The weighted growth as a real series. -/
lemma weights_real {H : ℕ → ℝ} (hT : X.α ≤ T) (hm : 1 ≤ m) (p : ℕ)
    (h : ∑' a : ℤ, priceWeight X p a *
        ENNReal.ofReal (priceExcess X T (m+1) a - priceExcess X T m a) ≤
      ENNReal.ofReal (H p * priceMoment X T m p)) :
    Summable (fun a : ℤ => X.d * (1 + |X.d * a|) ^ p *
        (priceExcess X T (m+1) a - priceExcess X T m a)) ∧
      ∑' a : ℤ, X.d * (1 + |X.d * a|) ^ p *
        (priceExcess X T (m+1) a - priceExcess X T m a) ≤ max (H p) 0 * priceMoment X T m p := by
  have hd := (unit_pos X).le
  have h1 : 0 ≤ priceMoment X T m p := zero_le_one.trans (one_le_moment X hT m p)
  have pos (a : ℤ) : 0 ≤ X.d * (1 + |X.d * a|) ^ p := by positivity
  refine real_series (fun a => mul_nonneg (pos a) (sub_nonneg.2 (excess_mono X hm T a)))
    (by positivity) ?_
  simp_rw [ENNReal.ofReal_mul (pos _)]
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) h1))

/-- The weight in physical prices is at most the one in sticky prices. -/
lemma weight_scale {j : ℕ} (hj : 1 ≤ j) (a : ℤ) :
    (1 + |(a:ℝ)|) ^ (2*j-2) * X.d ^ (2*j-1) ≤ X.d * (1 + |X.d * a|) ^ (2*j-2) := by
  have hd := unit_pos X
  have e : X.d ^ (2*j-1) = X.d * X.d ^ (2*j-2) := by rw [← pow_succ']; congr 1; omega
  rw [e, mul_left_comm, ← mul_pow, abs_mul, abs_of_pos hd]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hd.le
  nlinarith [mesh_le_one X]

/-- **Claim 2 and the growth of the even moments.** -/
lemma even_bound {H K : ℕ → ℝ} (hT : X.α ≤ T)
    (hw : ∀ m : ℕ, 1 ≤ m → ∀ p : ℕ, ∑' a : ℤ, priceWeight X p a *
        ENNReal.ofReal (priceExcess X T (m+1) a - priceExcess X T m a) ≤
      ENNReal.ofReal (H p * priceMoment X T m p))
    (hb : ∀ q : ℕ, 1 ≤ q → ∫ ω, |priceGap X T 1 ω| ^ q ∂X.law ≤ K q) {j : ℕ} (hj : 1 ≤ j) :
    ∀ m : ℕ, 1 ≤ m → ∫ ω, |priceGap X T m ω| ^ (2*j) ∂X.law ≤
      growthConstant j (max (H (2*j-2)) 0) (K (2*j)) * (m:ℝ)^j := by
  have hd := unit_pos X
  have hj2 : 2*j-2+2 = 2*j := by omega
  have hexp : (((2*j-2 : ℕ) : ℝ)) / (((2*j-2 : ℕ) : ℝ) + 2) = 1 - (j:ℝ)⁻¹ := by
    have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  let g := fun (m : ℕ) (a : ℤ) => priceExcess X T (m+1) a - priceExcess X T m a
  have g0 (m : ℕ) (hm : 1 ≤ m) (a : ℤ) : 0 ≤ g m a := sub_nonneg.2 (excess_mono X hm T a)
  have le (m : ℕ) (hm : 1 ≤ m) (a : ℤ) : (1 + |(a:ℝ)|) ^ (2*j-2) * (X.d ^ (2*j-1) * g m a) ≤
      X.d * (1 + |X.d * a|) ^ (2*j-2) * g m a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_scale X hj a) (g0 m hm a)
  have sum (m : ℕ) (hm : 1 ≤ m) : Summable fun a : ℤ =>
      (1 + |(a:ℝ)|) ^ (2*j-2) * (X.d ^ (2*j-1) * g m a) :=
    (weights_real X hT hm _ (hw m hm (2*j-2))).1.of_nonneg_of_le (fun a => by
      have := g0 m hm a
      positivity) (le m hm)
  refine growth_of_increments hj (C := max (H (2*j-2)) 0) (K₁ := K (2*j))
    (B := fun m => ∫ ω, |priceGap X T m ω| ^ (2*j) ∂X.law)
    (S := fun m => ∫ ω, (1 + |priceGap X T m ω|) ^ (2*j) ∂X.law)
    (d := fun m a => X.d ^ (2*j-1) * g m a)
    (fun m _ => integral_nonneg fun ω => by positivity)
    (fun m _ => ⟨integral_nonneg fun ω => by positivity,?_⟩)
    (fun m hm a => mul_nonneg (by positivity) (g0 m hm a))
    (fun m hm => even_growth X hm T hj) sum (fun m hm => ?_) (hb (2*j) (by omega))
  · calc ∫ ω, (1 + |priceGap X T m ω|) ^ (2*j) ∂X.law
        ≤ ∫ ω, 2^(2*j) * (1 + |priceGap X T m ω| ^ (2*j)) ∂X.law :=
          integral_mono (gap_int X hT m (2*j))
            (((integrable_const (1:ℝ)).add (gap_pow_int X hT m (2*j))).const_mul _)
            fun ω => one_add_pow_le (2*j) _
      _ = 2^(2*j) * (1 + ∫ ω, |priceGap X T m ω| ^ (2*j) ∂X.law) := by
          rw [integral_const_mul, integral_add (integrable_const _) (gap_pow_int X hT m (2*j))]
          simp
  · obtain ⟨s1,s2⟩ := weights_real X hT hm _ (hw m hm (2*j-2))
    refine ((sum m hm).tsum_le_tsum (le m hm) s1).trans (s2.trans (le_of_eq ?_))
    simp only [priceMoment, hj2, hexp]

/-- The increment over m sites has the same law at every site. -/
lemma gap_law (T : ℝ) (i : ℤ) (m : ℕ) :
    IdentDistrib (fun ω => X.score 0 T 0 i ω - X.score 0 T 0 (i + m) ω) (priceGap X T m)
      X.law X.law := by
  let t := X.physical T
  have hΦ : Measurable fun Y : ScoreField =>
      X.d * ((Y 0 (initialWindow t) .output 0).1 - (Y m (initialWindow t) .output 0).1) :=
    ((observe_meas .output 0 t 0).fst.sub (observe_meas .output 0 t m).fst).const_mul _
  have key := (score_field_law (cell_inputs X.clocks) i).comp hΦ
  have hw : X.slab 0 T = initialWindow t := by
    apply Subtype.ext
    simp [t, Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  convert key using 1
  · funext ω
    simp only [Diagram.score, hw, zero_div, Function.comp_def, shift, scores, zero_add]
    rw [add_comm (m:ℤ) i]
    ring
  · funext ω
    simp only [priceGap, Diagram.score, hw, zero_div, Function.comp_def, scores]
    ring

end OneDiagram

/-- E:mix-6 for the energy, from its first line. -/
theorem energy_step (h : UniformExcessWeights.{v}) : UniformEnergyStep.{v} := by
  obtain ⟨H,hH⟩ := h
  refine ⟨max (H 0) 0,fun S _ X T hT m hm => ?_⟩
  obtain ⟨-,hw⟩ := hH S X T hT m hm
  have hd := unit_pos X
  obtain ⟨-,s2⟩ := weights_real X hT hm 0 (hw 0)
  have one : priceMoment X T m 0 = 1 := by simp [priceMoment]
  simp only [pow_zero, mul_one, one] at s2
  have hs := ((priceMoments.{v}).2 X.α S X.law X.N X.B X.clocks (X.physical T) (m:ℤ)
    (by exact_mod_cast hm)).2.2.2.1.mul_left (X.d^2)
  have sq (n : ℕ) : ∫ ω, priceGap X T n ω ^ 2 ∂X.law =
      X.d^2 * flatMoment X.law X.N X.B (X.physical T) n 2 := by
    have := gap_even X T n 1
    simpa only [mul_one, sq_abs] using this
  have e : (∫ ω, priceGap X T (m+1) ω ^ 2 ∂X.law) / 2 - (∫ ω, priceGap X T m ω ^ 2 ∂X.law) / 2 =
      ∑' a : ℤ, X.d * (priceExcess X T (m+1) a - priceExcess X T m a) := by
    rw [sq, sq]
    refine Eq.trans ?_ (hs.tsum_eq.symm.trans (tsum_congr fun a => ?_))
    · push_cast; ring
    · rw [excess_scale, excess_scale]
      change _ * (FlatIncrements.excess X.law X.N X.B (X.physical T) (m+1) a -
        FlatIncrements.excess X.law X.N X.B (X.physical T) m a) = _
      ring
  refine ⟨by simpa only [sq_abs] using gap_pow_int X hT m 2,?_,?_⟩
  · rw [e]
    exact tsum_nonneg fun a => mul_nonneg hd.le (sub_nonneg.2 (excess_mono X hm T a))
  · rw [e]
    exact s2

/-- E:mix-6 for all moments, from its first line and the first bond. -/
theorem spatial_moments (h : UniformExcessWeights.{v}) (hS : UniformSpatialSlope.{v}) :
    UniformSpatialMoments.{v} := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨K,hK⟩ := first_moments hS
  refine ⟨fun q => 1 + growthConstant q (max (H (2*q-2)) 0) (K (2*q)),?_⟩
  intro S _ X T hT q i m hq hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have even := even_bound X hT (fun m hm => (hH S X T hT m hm).2)
    (fun q hq => (hK S X T hT q hq).2) hq m hm
  obtain ⟨-,-,mom⟩ := moment_of_even (p := q) (by omega) hm0 (gap_meas X hT m)
    (gap_pow_int X hT m (2*q)) even
  simp only [Real.rpow_natCast] at mom
  have law := (gap_law X T i m).comp (show Measurable fun x : ℝ => |x| ^ q by fun_prop)
  refine ⟨law.integrable_iff.2 (gap_pow_int X hT m q),law.integral_eq.trans_le (mom.trans_eq ?_)⟩
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
  congr 1
  ring

/-- **L:mix-a5.** -/
theorem spatialMomentsSupply : SpatialMomentsSupply.{v} := fun hS hU hC =>
  have h := excess_weights hS hU hC
  ⟨h,energy_step h,spatial_moments h hS⟩

end TetrominoDeposition.Mix
