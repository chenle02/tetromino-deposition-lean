/-
Le Chen. Fourth moments and centring on the given law. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMixedTransfer.Gradients
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Gaussian.ProfileInputClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Transfer

open Graphical Ages Cell Endgame Gaussian.Transfer

universe u

variable {σ : Gaussian.Law} {c : ℝ} {C : ℝ → ℝ}

/-- Integrable stationary increments make the coordinate means additive.
The block-average clause of AnchorAttains fixes the additive slope. -/
lemma centred (hs : AnchorAttains.{u} 0 σ) (j : ℤ) : (∫ X, X j ∂σ) = 0 := by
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

lemma moment {Y : Ω → ℝ} {p : ℕ} (hp : 4 ≤ p) {m : ℕ}
    (hy : MemLp Y (ENNReal.ofReal p) P)
    (hb : lpNorm Y (ENNReal.ofReal p) P ≤ C p * Real.sqrt m) :
    Moment P Y p (C p ^ p) (Real.sqrt m) := by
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

lemma profile_input (hs : AnchorAttains.{u} 0 σ) (hp : CommonPast.{u} 0 σ)
    (hc : 0 < c) (h : AnchorProfileMoments.{u} c C) : Gaussian.ProfileInput σ := by
  let _ := hs.1
  have hm : SpatialMoments σ id (fun p => C p ^ p) := by
    intro p hp4 y m hm
    obtain ⟨hy, _, _, hb⟩ := h σ hs hp p (by exact_mod_cast show 1 ≤ p by omega) m hm
    obtain ⟨_, hi, he⟩ := moment hp4 hy hb
    have law := hs.2.2.1 y
    have hi' := law.integrable_comp hi
    have he' := (law.integral_comp hi.aestronglyMeasurable).trans_le he
    refine ⟨((measurable_pi_apply (y+m)).sub (measurable_pi_apply y)).aemeasurable, ?_, ?_⟩
    · simpa only [Function.comp_def, id_eq, repin, shift, zero_add, add_comm (m : ℤ)] using hi'
    · simpa only [Function.comp_def, id_eq, repin, shift, zero_add, add_comm (m : ℤ)] using he'
  obtain ⟨L,hL,h4⟩ := Gaussian.fourth_oscillation (spatialOscillation.{u}.2.1 _ σ hm)
  refine ⟨hs.2.1, fun i => ⟨hs.2.2.2.1 i, centred hs i⟩, ?_, c, L, hc, hL,
    fun n hn => ⟨(h σ hs hp 4 (by norm_num) n hn).2.1, h4 n hn⟩⟩
  intro y
  have e : (fun (X : Profile ℝ) i => X (y+i) - X y) = fun X => repin (shift y X) := by
    funext X i
    simp [repin, shift, add_comm]
  rw [e]
  exact (hs.2.2.1 y).map_eq

variable [IsProbabilityMeasure P] {N : Ω → Counts}

lemma flat_moments (hN : Clocks P N) (h : AnchorFlatMoments.{u} C)
    (t : Time) (ht : 0 < t) :
    SpatialMoments P (flatField N t) (fun p => C p ^ p) := by
  intro p hp i m hm
  have hi := translated_clocks hN i
  obtain ⟨hy, hb⟩ := h p (by exact_mod_cast show 1 ≤ p by omega) m hm Ω P _ hi t ht
  let X := fun ω => anchorScore (shift i ∘ N) t 0 m ω - anchorScore (shift i ∘ N) t 0 0 ω
  let Y := fun ω => flatField N t ω (i+m) - flatField N t ω i
  have eq : X =ᵐ[P] Y := by
    filter_upwards [(depth_and_good hN).2, (depth_and_good hi).2] with ω hn hni
    unfold X Y anchorScore flatField
    rw [flat_score hni, flat_score hni]
    simp only [Function.comp_apply, translated_flat hn, zero_add, add_comm (m : ℤ)]
  obtain ⟨hX, hI, hB⟩ := moment hp hy hb
  have eq' : (fun ω => |X ω| ^ (p : ℝ)) =ᵐ[P] fun ω => |Y ω| ^ (p : ℝ) :=
    eq.mono fun ω he => by simp only [he]
  exact ⟨hX.congr eq, hI.congr eq', (integral_congr_ae eq'.symm).trans_le hB⟩

lemma flat_fourth (hN : Clocks P N) (h : AnchorFlatMoments.{u} C) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : Time, 0 < t → ∀ m : ℕ, 1 ≤ m → Fourth P (flatField N t) m L := by
  obtain ⟨L, hL, h4⟩ := spatialOscillation.{u}.1 (fun p => C p ^ p) 4 (by norm_num)
  refine ⟨L, hL, fun t ht m hm => ?_⟩
  obtain ⟨_, hi, hb⟩ := h4 Ω P _ (flat_moments hN h t ht) m hm 0
  have hs : Real.sqrt m ^ 4 = (m : ℝ)^2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  simp only [abs_of_nonneg (SpatialOscillation.osc_pos _ _ _), Real.rpow_ofNat, hs] at hi hb
  exact ⟨(measurable_flat hN.1 t).aemeasurable, hi, hb⟩

end TetrominoDeposition.Sh.Transfer
