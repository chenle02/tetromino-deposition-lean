/-
Le Chen. D. A fixed-distance second moment passes to the same profile by the
common-past coupling.
-/
module

public import TetrominoDeposition.Sh.Spatial.Range
public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

variable {C : ℝ → ℝ} {ν : Measure (Profile ℝ)}

lemma eventual_increments (hm : SquareConversion) (hl : AnchorLaws.{u}) (hg : AnchorSpeedShape.{u})
    (hu : TiltedColumnMean.{u}) (hf : AnchorFlatMoments.{u} C)
    (hv : AnchorVarianceLower.{u}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ n : ℕ, 2 ≤ n →
          ∀ᶠ t : Time in atTop, c * n ≤ ∫ ω, flatDiff N n t ω ^ 2 ∂P := by
  obtain ⟨c,t₀,hc,_,H⟩ := hv
  refine ⟨c,hc,?_⟩
  intro Ω _ P _ N hn n h₂
  filter_upwards [eventually_ge_atTop t₀, mad_range hm hl hg hu hf hn hc n] with t ht hr
  have h := (H Ω P N hn t ht).1
  let A := anchorHalfMoment P N t
  have grow : ∀ j : ℕ, 1 ≤ j → j ≤ n → c * ((j:ℝ) - 1) ≤ A j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [Nat.cast_one,sub_self,mul_zero]
      exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
    | succ j hj ih =>
      intro hjn
      have hj' : j ≤ n := by omega
      have hstep : c ≤ A (j+1) - A j := h j hj ((Nat.cast_le.mpr hj').trans hr)
      rw [Nat.cast_succ]
      linarith only [hstep, ih hj']
  have hs := grow n (by omega) le_rfl
  have he : (∫ ω, flatDiff N n t ω ^ 2 ∂P) = 2 * A n := by
    unfold A anchorHalfMoment
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact integral_congr_ae (.of_forall fun ω => by unfold flatDiff anchorDiff; ring)
  rw [he]
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast h₂
  nlinarith

lemma profile_norm (hm : ScoreMaxima) (ha : AnchorAttains.{u} 0 ν) (hc : CommonPast.{u} 0 ν)
    (hf : AnchorFlatMoments.{u} C) {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    let Y := fun p : Profile ℝ => p n
    MemLp Y (ENNReal.ofReal q) ν ∧
    (∫ p, |Y p| ∂ν) ≤ lpNorm Y (ENNReal.ofReal q) ν ∧
      lpNorm Y (ENNReal.ofReal q) ν ≤ C q * √(n:ℝ) := by
  obtain ⟨Ω,_,P,_,N,_,hN⟩ := Cell.bits_exist.{u} 1
  let _ := ha.1
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by exact_mod_cast ENNReal.ofReal_le_ofReal hq
  have H := hf q hq n hn Ω P N hN.1
  obtain ⟨hy,ht⟩ := norm_limit hm ha hc hN.1 hp ENNReal.ofReal_ne_top n
    fun t h => (H t h).1
  refine ⟨hy,?_,le_of_tendsto ht ((eventually_gt_atTop (0:Time)).mono fun t h => (H t h).2)⟩
  have h := ENNReal.toReal_mono hy.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)
  simpa only [toReal_eLpNorm,lpNorm_one_eq_integral_norm hy.aestronglyMeasurable,
    Real.norm_eq_abs] using h

lemma profile_second (hm : ScoreMaxima) (ha : AnchorAttains.{u} 0 ν) (hc : CommonPast.{u} 0 ν)
    (hf : AnchorFlatMoments.{u} C) (hN : Clocks P N) {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (hl : ∀ᶠ t : Time in atTop, a ≤ ∫ ω, flatDiff N n t ω ^ 2 ∂P) :
    a ≤ ∫ z : Profile ℝ, z n ^ 2 ∂ν := by
  have H : ∀ t : Time, 0 < t → MemLp (flatDiff N n t) 2 P := by
    intro t ht
    have r := (hf 2 one_le_two n hn Ω P N hN t ht).1
    rw [ENNReal.ofReal_ofNat] at r
    exact r
  obtain ⟨hy,ht⟩ := norm_limit hm ha hc hN one_le_two ENNReal.ofNat_ne_top n H
  refine le_trans ?_ (Real.sq_sqrt (integral_nonneg (μ:=ν)
    (f:=fun z : Profile ℝ => z n ^ 2) fun _ => sq_nonneg _)).le
  rw [sqrt_second hy]
  refine ge_of_tendsto (ht.pow 2) ?_
  filter_upwards [hl,eventually_gt_atTop (0:Time)] with t h ht'
  rw [← sqrt_second (H t ht'),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact h

end TetrominoDeposition.Sh.AnchorMoment
