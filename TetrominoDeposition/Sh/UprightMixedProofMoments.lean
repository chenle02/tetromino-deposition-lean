/-
Le Chen. T:sh-order, I15b. Centring and fourth moments on the same law. Book, Chapter 20.
Adapted from Sh/AnchorMixedTransfer/Moments.lean (SQ2 M2).
-/
module

public import TetrominoDeposition.Sh.UprightMixedProofGradients
public import TetrominoDeposition.Cell.StationaryMomentsUpper
public import TetrominoDeposition.Goe.VarianceMoments
public import TetrominoDeposition.Gaussian.ProfileInputClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Sh.UprightTransfer

open Graphical Ages Cell Endgame Gaussian.Transfer

universe u

variable {σ : Gaussian.Law}

/-- Integrable stationary increments make the coordinate means additive.
The block-average clause of Upright.Equilibrium.Attains fixes the additive slope. -/
lemma centred (hs : Upright.Equilibrium.Attains.{u} 0 σ) (j : ℤ) : (∫ X, X j ∂σ) = 0 := by
  let f := fun i : ℤ => ∫ X, X i ∂σ
  have hi := hs.2.2.2.1
  have add (a b : ℤ) : f (a+b) - f b = f a := by
    have e := (hs.2.2.1 b).integral_comp (f := fun X => X a) (hi a).aestronglyMeasurable
    simp only [Function.comp_apply, repin, shift, zero_add, integral_sub (hi _) (hi _)] at e
    exact e
  have h0 : f 0 = 0 := by simpa using (add 0 0).symm
  have nat (n : ℕ) : f n = n * f 1 := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℤ), sub_eq_iff_eq_add.mp (add 1 n), ih, Nat.cast_succ]
      ring
  have h1 : f 1 = 0 := by
    have h := hs.2.2.2.2.1
    simp only [sub_zero] at h
    refine abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h ?_)
      (abs_nonneg _))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have e : (∫ X, X n / (n : ℝ) ∂σ) = f 1 := by
      rw [integral_div, show (∫ X, X n ∂σ) = _ from nat n]
      exact mul_div_cancel_left₀ _ (by positivity)
    exact (congrArg abs e.symm).trans_le abs_integral_le_integral_abs
  change f j = 0
  induction j using Int.induction_on with
  | zero => exact h0
  | succ i ih => rw [add_comm, sub_eq_iff_eq_add.mp (add 1 i), ih, h1, add_zero]
  | pred i ih =>
    have he := add 1 (-(i:ℤ)-1)
    rw [show (1:ℤ) + (-i-1) = -i by omega, ih, h1] at he
    linarith

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

lemma moment {C : ℝ} {Y : Ω → ℝ} {p : ℕ} (hp : 4 ≤ p) {m : ℕ}
    (hy : MemLp Y (ENNReal.ofReal p) P)
    (hb : lpNorm Y (ENNReal.ofReal p) P ≤ C * Real.sqrt m) :
    Moment P Y p (C ^ p) (Real.sqrt m) := by
  have hp' : (0 : ℝ) < p := by positivity
  have he := ENNReal.ofReal_pos.mpr hp'
  have hi := hy.integrable_norm_rpow he.ne' ENNReal.ofReal_ne_top
  rw [lpNorm_eq_integral_norm_rpow_toReal he.ne' ENNReal.ofReal_ne_top
    hy.aestronglyMeasurable] at hb
  simp only [ENNReal.toReal_ofReal hp'.le, Real.norm_eq_abs] at hi hb
  refine ⟨hy.aestronglyMeasurable.aemeasurable, hi, ?_⟩
  have hn : 0 ≤ ∫ ω, |Y ω| ^ (p : ℝ) ∂P :=
    integral_nonneg (μ := P) (fun ω => Real.rpow_nonneg (abs_nonneg (Y ω)) (p : ℝ))
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hn _) hb p
  rwa [Real.rpow_inv_natCast_pow hn (by omega), mul_pow, ← Real.rpow_natCast (Real.sqrt m)] at h

variable [IsProbabilityMeasure P] {N : Ω → Counts}

/-- The flat constants are independent of age and of the center. -/
lemma flat_moments (hN : Clocks P N) (h : Upright.FlatMoments.{u}) :
    ∃ K : ℕ → ℝ, ∀ t : Time, 0 < t → SpatialMoments P (flatField N t) K := by
  have ex (p : ℕ) : ∃ K : ℝ, 4 ≤ p → ∀ t : Time, 0 < t → ∀ i : ℤ, ∀ m : ℕ, 1 ≤ m →
      Moment P (fun ω => flatField N t ω (i+m) - flatField N t ω i) p K (Real.sqrt m) := by
    by_cases hp : 4 ≤ p
    · obtain ⟨C, _, bound⟩ := h p (by exact_mod_cast show 1 ≤ p by omega)
      refine ⟨C^p, fun _ t ht i m hm => ?_⟩
      have hi := translated_clocks hN i
      obtain ⟨hy, hb⟩ := bound Ω P _ hi t ht m hm
      let X := fun ω => Upright.field (shift i ∘ N) t 0 m ω - Upright.field (shift i ∘ N) t 0 0 ω
      let Y := fun ω => flatField N t ω (i+m) - flatField N t ω i
      have eq : X =ᵐ[P] Y := by
        filter_upwards [(depth_and_good hN).2, (depth_and_good hi).2] with ω hn hni
        unfold X Y Upright.field flatField
        rw [flat_score hni, flat_score hni]
        simp only [Function.comp_apply, translated_flat hn, zero_add, add_comm (m : ℤ)]
      obtain ⟨hX, hI, hB⟩ := moment hp hy hb
      have eq' : (fun ω => |X ω| ^ (p : ℝ)) =ᵐ[P] fun ω => |Y ω| ^ (p : ℝ) :=
        eq.mono fun ω he => by simp only [he]
      exact ⟨hX.congr eq, hI.congr eq', (integral_congr_ae eq'.symm).trans_le hB⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose K hK using ex
  exact ⟨K, fun t ht p hp => hK p hp t ht⟩

/-- Test the two-site limit against capped powers, then remove the cap
by monotone convergence as in Cell.StationaryMoments.upper. No lower
bound on stationary increments is needed for the mixed estimate. -/
lemma stationary_moments (hN : Clocks P N) [IsProbabilityMeasure σ]
    (hs : Upright.Equilibrium.Attains.{u} 0 σ) (hc : Upright.Tilts.CommonPast.{u} 0 σ)
    {K : ℕ → ℝ} (h : ∀ t : Time, 0 < t → SpatialMoments P (flatField N t) K) :
    SpatialMoments σ id K := by
  intro p hp i m hm
  let J : Finset ℤ := {i + (m:ℤ), i}
  let a : J := ⟨i+m, by simp [J]⟩
  let b : J := ⟨i, by simp [J]⟩
  have cont : Continuous (fun z : J → ℝ => z a - z b) :=
    (continuous_apply _).sub (continuous_apply _)
  have step := (common_limit hN hs hc J).continuous_comp cont
  have hY : Measurable (fun X : Profile ℝ => X (i+m) - X i) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine ⟨hY.aemeasurable, ?_⟩
  simp only [id_eq, Real.rpow_natCast]
  apply StationaryMoments.remove_cap ((continuous_abs.measurable.comp hY).pow_const p)
    (fun _ => pow_nonneg (abs_nonneg _) _)
  intro k
  have ht := Goe.VarianceMoments.test step (φ := fun x : ℝ => min (|x| ^ p) (k:ℝ))
    ((continuous_abs.pow p).min continuous_const) (K := (k:ℝ)) (fun x => by
      rw [abs_of_nonneg (by positivity : 0 ≤ min (|x| ^ p) (k:ℝ))]
      exact min_le_right _ _)
  change Tendsto (fun t => ∫ ω, min (|repin (flatField N t ω) (i+m) -
      repin (flatField N t ω) i| ^ p) (k:ℝ) ∂P) atTop
    (𝓝 (∫ X, min (|X (i+m) - X i| ^ p) (k:ℝ) ∂σ)) at ht
  simp only [repin, sub_sub_sub_cancel_right] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : Time)] with t ht
  have hh := (h t ht p hp i m hm).2
  simp only [Real.rpow_natCast] at hh
  refine le_trans (integral_mono_of_nonneg ?_ hh.1 ?_) hh.2
  · exact Eventually.of_forall fun _ => le_min (pow_nonneg (abs_nonneg _) _) (by positivity)
  · exact Eventually.of_forall fun _ => min_le_left _ _

lemma flat_fourth (hN : Clocks P N) {K : ℕ → ℝ}
    (h : ∀ t : Time, 0 < t → SpatialMoments P (flatField N t) K) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : Time, 0 < t → ∀ m : ℕ, 1 ≤ m → Fourth P (flatField N t) m L := by
  obtain ⟨L, hL, h4⟩ := spatialOscillation.{u}.1 K 4 (by norm_num)
  refine ⟨L, hL, fun t ht m hm => ?_⟩
  obtain ⟨_, hi, hb⟩ := h4 Ω P _ (h t ht) m hm 0
  have hs : Real.sqrt m ^ 4 = (m : ℝ)^2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  simp only [abs_of_nonneg (SpatialOscillation.osc_pos _ _ _), Real.rpow_ofNat, hs] at hi hb
  exact ⟨(measurable_flat hN.1 t).aemeasurable, hi, hb⟩

end TetrominoDeposition.Sh.UprightTransfer
