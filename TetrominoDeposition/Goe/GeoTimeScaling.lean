/-
Le Chen. The clauses on Brownian inputs at the dyadic durations in (0,1] give the forms at all
durations. At any other duration h the limit is the rescaling of its time-one kernel by q =
h^(1/3), and a Brownian input is again Brownian after the same rescaling.
-/
module

public import TetrominoDeposition.Goe.GeoBrownian.Interfaces
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Order.IsLUB

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### Rescaling -/

/-- Space q² and height q preserve the variance rate. -/
private noncomputable def shrink (q : ℝ) (b : ℝ → ℝ) : ℝ → ℝ := fun x => b (q ^ 2 * x) / q

private lemma brownian_shrink {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ}
    {q : ℝ} (hq : 0 < q) (hb : LineBrownian Q 2 B) :
    LineBrownian Q 2 (fun s => shrink q (B s)) where
  measurable := measurable_pi_iff.mpr fun _ => hb.measurable.eval.div_const q
  continuous s := ((hb.continuous s).comp (continuous_const.mul continuous_id)).div_const q
  pinned s := by simp [shrink, hb.pinned]
  independent := by
    have ht : HasIndepIncrements (fun x s => B s (q ^ 2 * x)) Q :=
      fun n t h => hb.independent n (fun i => q ^ 2 * t i)
        (fun _ _ hij => mul_le_mul_of_nonneg_left (h hij) (sq_nonneg _))
    simpa only [smul_eq_mul, shrink, div_eq_inv_mul] using ht.smul q⁻¹
  gaussian x y hxy := by
    have h := gaussianReal_div_const
      (hb.gaussian _ _ (mul_le_mul_of_nonneg_left hxy (sq_nonneg q))) q
    have hq2 : NNReal.mk (q ^ 2) (sq_nonneg q) ≠ 0 := by
      exact fun he => (pow_ne_zero 2 hq.ne') (congrArg NNReal.toReal he)
    rw [zero_div, ← mul_sub, Real.toNNReal_mul (sq_nonneg _),
      Real.toNNReal_of_nonneg (sq_nonneg q), mul_comm _ (y - x).toNNReal,
      ← mul_assoc, mul_div_cancel_right₀ _ hq2] at h
    simpa only [shrink, sub_div] using h

private noncomputable def enlarge (q : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  ((fun x => q * p.1 (x / q ^ 2)), fun y => q * p.2 (y / q ^ 2))

private noncomputable def dilate (q : ℝ) (k : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => q * k (x / q ^ 2) (y / q ^ 2)

/-- The spatial rescaling is onto. This identity also holds for the real
supremum of an unbounded family. -/
private lemma enlarge_pair {q : ℝ} (hq : 0 < q) (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ) :
    enlarge q (shrink q b, forward k (shrink q b)) = (b, forward (dilate q k) b) := by
  have hn := pow_ne_zero 2 hq.ne'
  refine Prod.ext ?_ ?_
  · funext x
    simp only [enlarge, shrink, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hq.ne']
  · funext y
    simp only [enlarge, forward, shrink, dilate, Real.mul_iSup_of_nonneg hq.le]
    refine Function.Surjective.iSup_congr (fun u : ℝ => q ^ 2 * u)
      (fun x => ⟨x / q ^ 2, mul_div_cancel₀ x hn⟩) ?_
    intro u
    rw [mul_div_cancel_left₀ _ hn, mul_add, mul_div_cancel₀ _ hq.ne']

/-! ### One kernel -/

private lemma row_back {q : ℝ} (hq : 0 < q) (b : ℝ → ℝ) (x : ℝ) :
    q * shrink q b (x / q ^ 2) = b x :=
  congrFun (congrArg Prod.fst (enlarge_pair hq (fun _ _ => 0) b)) x

private lemma forward_scale {q : ℝ} (hq : 0 < q) (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (y : ℝ) :
    q * forward k (shrink q b) (y / q ^ 2) = forward (dilate q k) b y :=
  congrFun (congrArg Prod.snd (enlarge_pair hq k b)) y

private lemma reverse_scale {q : ℝ} (hq : 0 < q) (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (x : ℝ) :
    q * reverseInput k (shrink q b) (x / q ^ 2) = reverseInput (dilate q k) b x := by
  have hn := pow_ne_zero 2 hq.ne'
  simp only [reverseInput, shrink, dilate, Real.mul_iInf_of_nonneg hq.le]
  refine Function.Surjective.iInf_congr (fun u : ℝ => q ^ 2 * u)
    (fun y => ⟨y / q ^ 2, mul_div_cancel₀ y hn⟩) fun u => ?_
  rw [mul_div_cancel_left₀ _ hn, mul_sub, mul_div_cancel₀ _ hq.ne']

private lemma enlarge_measurable (q : ℝ) : Measurable (enlarge q) := by
  unfold enlarge; fun_prop

/-! ### The kernels of a limit -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

private lemma one_dyadic : IsDyadic 1 := ⟨1, 0, by norm_num⟩

/-- A duration that is not dyadic in (0,1] comes from time one. -/
private lemma from_one (hk : GeoLimit μ w φ P k) {h : ℝ} (hh : 0 < h) (hn : ¬(IsDyadic h ∧ h ≤ 1)) :
    ∃ q : ℝ, 0 < q ∧ q ^ 3 = h ∧ ∀ ω, k h ω = dilate q (k 1 ω) := by
  refine ⟨h ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hh _, ?_, fun ω => ?_⟩
  · rw [← Real.rpow_mul_natCast hh.le]; norm_num
  · have e : (h ^ (1 / 3 : ℝ)) ^ 2 = h ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul_natCast hh.le]; norm_num
    funext x y
    rw [hk.filled h hh hn, dilate, e]

/-- **No drift**, at all durations. -/
public theorem limitDrift_of_dyadic (H : LimitDriftDyadic) : LimitDrift := by
  intro T Ω _ _ μ _ w φ P _ k hw hk h hh S _ Q _ B hB
  by_cases hd : IsDyadic h ∧ h ≤ 1
  · exact H T Ω μ w φ P k hw hk h hd.1 hh hd.2 S Q B hB
  obtain ⟨q, hq, -, e⟩ := from_one hk hh hd
  have h1 := H T Ω μ w φ P k hw hk 1 one_dyadic one_pos le_rfl S Q _ (brownian_shrink hq hB)
  have m : Measurable fun (f : ℝ → ℝ) (y : ℝ) => q * f (y / q ^ 2) := by fun_prop
  have h2 := h1.comp m
  have e1 : (fun (p : Ω × S) y => forward (k h p.1) (B p.2) y - forward (k h p.1) (B p.2) 0) =
      (fun (f : ℝ → ℝ) (y : ℝ) => q * f (y / q ^ 2)) ∘ fun (p : Ω × S) y =>
        forward (k 1 p.1) (shrink q (B p.2)) y - forward (k 1 p.1) (shrink q (B p.2)) 0 := by
    funext p y
    have h0 := forward_scale hq (k 1 p.1) (B p.2) 0
    rw [zero_div] at h0
    simp only [Function.comp_apply]
    rw [mul_sub, forward_scale hq, h0, e]
  have e2 : B = (fun (f : ℝ → ℝ) (y : ℝ) => q * f (y / q ^ 2)) ∘ fun s => shrink q (B s) := by
    funext s y
    exact (row_back hq (B s) y).symm
  rw [e1]
  conv => arg 2; rw [e2]
  exact h2

/-- **The mean with a drift**, at all durations. -/
public theorem limitMean_of_dyadic (H : LimitMeanDyadic) : LimitMean := by
  intro T Ω _ _ μ _ w φ P _ k hw hk h p hh S _ Q _ B hB
  by_cases hd : IsDyadic h ∧ h ≤ 1
  · exact H T Ω μ w φ P k hw hk h p hd.1 hh hd.2 S Q B hB
  obtain ⟨q, hq, hq3, e⟩ := from_one hk hh hd
  obtain ⟨h1, h2⟩ := H T Ω μ w φ P k hw hk 1 (p * q) one_dyadic one_pos le_rfl S Q _
    (brownian_shrink hq hB)
  have e1 : (fun r : Ω × S => forward (k h r.1) (fun x => B r.2 x + p * x) 0) =
      fun r : Ω × S => q * forward (k 1 r.1) (fun x => shrink q (B r.2) x + p * q * x) 0 := by
    funext r
    have h0 := forward_scale hq (k 1 r.1) (fun x => B r.2 x + p * x) 0
    rw [zero_div] at h0
    rw [e, ← h0]
    congr 2
    funext x
    simp only [shrink]
    field_simp
  rw [e1]
  refine ⟨h1.const_mul q, ?_⟩
  rw [integral_const_mul, h2, ← hq3]
  ring

/-- **The reversible pair**, at all durations in (0,1]. -/
public theorem limitPair_of_dyadic (H : LimitPairDyadic) : LimitPair := by
  intro T Ω _ _ μ _ w φ P _ k hw hk S _ Q _ B hB h hh hh1
  by_cases hd : IsDyadic h ∧ h ≤ 1
  · exact H T Ω μ w φ P k hw hk S Q B hB h hd.1 hh hd.2
  obtain ⟨q, hq, -, e⟩ := from_one hk hh hd
  have h1 := (H T Ω μ w φ P k hw hk S Q _ (brownian_shrink hq hB) 1 one_dyadic one_pos le_rfl).comp
    (enlarge_measurable q)
  have e1 : (fun p : Ω × S => (B p.2, fullOutput (k h p.1) (B p.2))) = enlarge q ∘
      fun p : Ω × S => (shrink q (B p.2), fullOutput (k 1 p.1) (shrink q (B p.2))) := by
    funext p
    rw [e]
    exact (enlarge_pair hq (k 1 p.1) (B p.2)).symm
  have e2 : (fun p : Ω × S =>
      ((fun x => reverseInput (k h p.1) (B p.2) x - reverseInput (k h p.1) (B p.2) 0),
        fun y => B p.2 y - reverseInput (k h p.1) (B p.2) 0)) = enlarge q ∘ fun p : Ω × S =>
      ((fun x => reverseInput (k 1 p.1) (shrink q (B p.2)) x -
          reverseInput (k 1 p.1) (shrink q (B p.2)) 0),
        fun y => shrink q (B p.2) y - reverseInput (k 1 p.1) (shrink q (B p.2)) 0) := by
    funext p
    have h0 := reverse_scale hq (k 1 p.1) (B p.2) 0
    rw [zero_div] at h0
    refine Prod.ext ?_ ?_
    · funext x
      simp only [Function.comp_apply, enlarge]
      rw [mul_sub, reverse_scale hq, h0, e]
    · funext y
      simp only [Function.comp_apply, enlarge]
      rw [mul_sub, row_back hq, h0, e]
  rw [e1, e2]
  exact h1

/-- The three implications together. -/
public theorem timeScaling_geo : TimeScaling :=
  ⟨limitDrift_of_dyadic, limitMean_of_dyadic, limitPair_of_dyadic⟩

end Geo
end TetrominoDeposition.Goe
