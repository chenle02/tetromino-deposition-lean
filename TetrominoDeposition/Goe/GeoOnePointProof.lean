/-
Le Chen. Proof of `Geo.GeoOnePoint`: the one-point law of the flat passage time converges to
F₁. The event that the passage time of level n is at most N is the event that one particle of
the flat exclusion process has made n jumps by time N. At the threshold x_n below this is one
lower orthant of the observed vector, with no error. The thresholds converge, and the limit is
continuous.
-/
module

public import TetrominoDeposition.Goe.GeoModelTarget
import TetrominoDeposition.Goe.FlatJumpProof
import TetrominoDeposition.Goe.FlatSeriesProof
import TetrominoDeposition.Goe.FlatTasepSeriesProof
import TetrominoDeposition.Goe.GoeCdfContinuous
import TetrominoDeposition.Goe.Airy1GumbelContrib.FddMeasure.FlatTasep

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### The law does not depend on the label -/

private lemma flatTime_shift (w : Weights) (i : ℤ) (k : ℕ) : ∀ j : ℤ,
    flatTime (fun u => w (u.1 - i, u.2)) k j = flatTime w k (j - i) := by
  induction k with
  | zero => intro j; rfl
  | succ k ih => intro j; simp only [flatTime, ih, sub_right_comm]

private lemma fair_shift {T : Type} [MeasurableSpace T] {μ : Measure T} {w : T → Weights}
    (h : FairWeights μ w) (i : ℤ) : FairWeights μ fun τ u => w τ (u.1 - i, u.2) where
  measurable := measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp h.measurable
  law u := h.law (u.1 - i, u.2)
  independent := h.independent.precomp (g := fun u : ℤ × ℤ => (u.1 - i, u.2)) fun a b e => by
    simp only [Prod.mk.injEq, sub_left_inj] at e
    exact Prod.ext e.1 e.2

private lemma time_law {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (h : FairWeights μ w) (N k : ℕ) (i : ℤ) :
    μ.real {τ | flatTime (w τ) k 0 ≤ N} =
      (AiryFdd.flatPosLaw N {i}).real
        {x | AiryFdd.flatInitial i + k ≤ x ⟨i, Finset.mem_singleton_self i⟩} := by
  rw [jumpTimeCdf T μ _ (fair_shift h i) N k i]
  simp only [flatTime_shift, sub_self]

/-! ### One orthant -/

/-- The threshold at which the orthant asks for n jumps. -/
private noncomputable def cut (N n : ℕ) : ℝ :=
  (2 * ((AiryFdd.bfpLabel N 0 : ℝ) - 1) - n) / AiryFdd.bfpScale N

/-- The one-time distribution function of the observed particle. -/
private noncomputable def cdf (N : ℕ) (x : ℝ) : ℝ := AiryFdd.flatTasepCdf N {0} fun _ => x

private lemma cdf_mono (N : ℕ) : Monotone (cdf N) := by
  intro x y h
  have := AiryFdd.flatTasepLaw_isProbabilityMeasure N {0}
  exact measureReal_mono fun v hv u hu => (hv u hu).trans h

private lemma cdf_cut {N : ℕ} (hN : 0 < N) (n : ℕ) :
    cdf N (cut N n) = (AiryFdd.flatPosLaw N {AiryFdd.bfpLabel N 0}).real
      {x | AiryFdd.flatInitial (AiryFdd.bfpLabel N 0) + n ≤
        x ⟨AiryFdd.bfpLabel N 0, Finset.mem_singleton_self _⟩} := by
  have move (J : Finset ℤ) (i : ℤ) (hJ : J = {i}) (h : i ∈ J) (c : ℤ) :
      (AiryFdd.flatPosLaw N J).real {x | c ≤ x ⟨i, h⟩} =
        (AiryFdd.flatPosLaw N {i}).real {x | c ≤ x ⟨i, Finset.mem_singleton_self i⟩} := by
    subst hJ; rfl
  rw [← move _ _ (Finset.image_singleton _ _)
    (Finset.mem_image_of_mem _ (Finset.mem_singleton_self (0 : ℝ))), cdf, AiryFdd.flatTasepCdf,
    AiryFdd.flatTasepLaw, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (AiryFdd.measurableSet_orthant _)]
  congr 2
  ext x
  have hs := AiryFdd.bfpScale_pos hN
  simp only [AiryFdd.orthant, AiryFdd.flatTasepObservation, mem_preimage, Set.mem_pi, mem_univ,
    true_imp_iff, mem_Iic, mem_ofPred_eq, cut, div_le_div_iff_of_pos_right hs, Subtype.forall,
    Finset.mem_singleton, AiryFdd.bfpCenter, AiryFdd.flatInitial]
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  constructor
  · intro h
    have := h rfl
    linarith
  · intro h _
    linarith

/-! ### Moving thresholds -/

private lemma moving {F : ℕ → ℝ → ℝ} (hF : ∀ N, Monotone (F N)) {G : ℝ → ℝ} (hG : Continuous G)
    (h : ∀ x, Tendsto (fun N => F N x) atTop (𝓝 (G x))) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => F (N n) (x n)) atTop (𝓝 (G y)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨t, h1, h2⟩ := (((hG.tendsto y).eventually (lt_mem_nhds ha)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Iio y))).exists
    filter_upwards [((h t).comp hN).eventually (lt_mem_nhds h1), hx.eventually (lt_mem_nhds h2)]
      with n h3 h4
    exact h3.trans_le (hF _ h4.le)
  · obtain ⟨t, h1, h2⟩ := (((hG.tendsto y).eventually (gt_mem_nhds ha)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi y))).exists
    filter_upwards [((h t).comp hN).eventually (gt_mem_nhds h1), hx.eventually (gt_mem_nhds h2)]
      with n h3 h4
    exact (hF _ h4.le).trans_lt h3

/-! ### The constants -/

/-- The time threshold of the level n. -/
private noncomputable def level (z : ℝ) (n : ℕ) : ℝ := 3 * n + sigma * (n : ℝ) ^ (1 / 3 : ℝ) * z

private lemma root_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- A bounded sequence divided by one that goes to infinity. -/
private lemma small {e r : ℕ → ℝ} {C : ℝ} (he : ∀ᶠ n in atTop, |e n| ≤ C)
    (hr : Tendsto r atTop atTop) : Tendsto (fun n => e n / r n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (hr.const_div_atTop C)
  filter_upwards [he, hr.eventually_gt_atTop 0] with n h1 h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
  gcongr

private lemma level_div (z : ℝ) : Tendsto (fun n : ℕ => level z n / n) atTop (𝓝 3) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := (3 : ℝ))).add (h.const_div_atTop (sigma * z))
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  have p1 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  have p2 : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn' _
  rw [level, add_div, mul_div_cancel_right₀ _ hn'.ne']
  congr 1
  nth_rewrite 3 [e]
  field_simp

private lemma level_floor (z : ℝ) : ∀ᶠ n : ℕ in atTop, 0 ≤ level z n ∧
    |(⌊level z n⌋₊ : ℝ) - level z n| ≤ 1 := by
  filter_upwards [(level_div z).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 3)),
    eventually_gt_atTop 0] with n h1 h2
  have h3 : 0 ≤ level z n := by
    have := mul_pos h1 (Nat.cast_pos.2 h2 : (0 : ℝ) < n)
    rw [div_mul_cancel₀ _ (Nat.cast_pos.2 h2 : (0 : ℝ) < n).ne'] at this
    exact this.le
  refine ⟨h3, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [Nat.floor_le h3, Nat.lt_floor_add_one (level z n)]

private lemma floor_div (z : ℝ) :
    Tendsto (fun n : ℕ => (⌊level z n⌋₊ : ℝ) / n) atTop (𝓝 3) := by
  have h := (level_div z).add
    (small ((level_floor z).mono fun _ h => h.2) tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [← add_div]; congr 1; ring

private lemma floor_atTop (z : ℝ) : Tendsto (fun n : ℕ => ⌊level z n⌋₊) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine ((floor_div z).pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_pos.2 hn : (0 : ℝ) < n).ne'

private lemma label_near (N : ℕ) : |(AiryFdd.bfpLabel N 0 : ℝ) - N / 6| ≤ 1 := by
  simp only [AiryFdd.bfpLabel, mul_zero, zero_mul, add_zero]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [Int.floor_le ((N : ℝ) / 6), Int.lt_floor_add_one ((N : ℝ) / 6)]

private lemma constant (z : ℝ) :
    2 * (sigma * z / 3 / (AiryFdd.bfpKappa * 3 ^ (1 / 3 : ℝ))) = (4 : ℝ) ^ (1 / 3 : ℝ) * z := by
  have h3 : (0 : ℝ) < 3 ^ (1 / 3 : ℝ) := by positivity
  have e1 : sigma = 2 * 3 ^ (1 / 3 : ℝ) := by
    rw [sigma, show (24 : ℝ) = 2 ^ (3 : ℝ) * 3 by norm_num,
      Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have e2 : (4 : ℝ) ^ (1 / 3 : ℝ) * 2 ^ (4 / 3 : ℝ) = 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    norm_num
  have h2 : (0 : ℝ) < 2 ^ (4 / 3 : ℝ) := by positivity
  rw [e1, AiryFdd.bfpKappa]
  field_simp
  linear_combination (-z) * e2

private lemma cut_tendsto (z : ℝ) : Tendsto (fun n : ℕ => cut ⌊level z n⌋₊ n) atTop
    (𝓝 (sigma * z / 3 / (AiryFdd.bfpKappa * 3 ^ (1 / 3 : ℝ)))) := by
  have hk := AiryFdd.bfpKappa_pos
  -- the numerator
  let e : ℕ → ℝ := fun n => 2 * ((AiryFdd.bfpLabel ⌊level z n⌋₊ 0 : ℝ) - 1) - n -
    sigma * z / 3 * (n : ℝ) ^ (1 / 3 : ℝ)
  have he : ∀ᶠ n in atTop, |e n| ≤ 5 := by
    filter_upwards [level_floor z] with n h
    have h1 := abs_le.1 (label_near ⌊level z n⌋₊)
    have h2 := abs_le.1 h.2
    simp only [level] at h1 h2
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [e, level] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have num := (small he root_atTop).const_add (sigma * z / 3)
  rw [add_zero] at num
  -- the scale
  have den : Tendsto (fun n : ℕ => AiryFdd.bfpKappa * ((⌊level z n⌋₊ : ℝ) / n) ^ (1 / 3 : ℝ)) atTop
      (𝓝 (AiryFdd.bfpKappa * 3 ^ (1 / 3 : ℝ))) :=
    ((floor_div z).rpow_const (.inl (by norm_num))).const_mul _
  refine (num.div den (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hr : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  rw [Pi.div_apply, cut, AiryFdd.bfpScale, Real.div_rpow (by positivity) (by positivity)]
  have hnum : sigma * z / 3 + e n / (n : ℝ) ^ (1 / 3 : ℝ) =
      (2 * ((AiryFdd.bfpLabel ⌊level z n⌋₊ 0 : ℝ) - 1) - n) / (n : ℝ) ^ (1 / 3 : ℝ) := by
    simp only [e]; field_simp; ring
  rw [hnum, ← mul_div_assoc, div_div_div_cancel_right₀ hr.ne']

/-! ### The limit -/

/-- **The one-point law of the flat passage time.** -/
public theorem geoOnePoint : GeoOnePoint := by
  intro T _ μ _ w hw z
  have key := moving cdf_mono (G := fun x => goeCdf (2 * x))
    (continuous_goeCdf.comp (continuous_const.mul continuous_id))
    (fun x => (flatSeries 0 x) ▸ flatTasepSeries {0} fun _ => x) (floor_atTop z) (cut_tendsto z)
  simp only [constant] at key
  refine key.congr' ?_
  filter_upwards [level_floor z, eventually_gt_atTop 0, (floor_atTop z).eventually_gt_atTop 0]
    with n h1 h2 h3
  rw [cdf_cut h3, ← time_law hw]
  congr 1
  ext τ
  have hs : 0 < sigma * (n : ℝ) ^ (1 / 3 : ℝ) := by unfold sigma; positivity
  rw [mem_ofPred_eq, mem_ofPred_eq, Nat.le_floor_iff h1.1, flatScaled, div_le_iff₀ hs, level]
  constructor <;> intro h <;> linarith

end Geo
end TetrominoDeposition.Goe
