/- Le Chen. P:sh-chord B4. Separated covariance, with truncation
in physical time and the moment bounds in normalized time. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.FarRows
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.FarMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

open Cell Edge

private def deep (N : Ω → Counts) (t : Time) (i : ℤ) (k : ℕ) : Set Ω :=
  {ω | chain (N ω) 0 (k+1) i (Ioc 0 t)}

private lemma deep_prob (hc : Inputs μ P N B) {t : Time} (ht : 0 < (t:ℝ)) (i : ℤ)
    {k : ℕ} (hk : 200 * (t:ℝ) ≤ k + 1) :
    P.real (toMeasurable P (deep N t i k)) ≤ 1 / (200 * t) := by
  rw [measureReal_def,measure_toMeasurable,← measureReal_def]
  have h := ((depth_and_good hc.1).1 0 t (zero_le (a := t)) i (k+1) (by omega)).2
  simp only [NNReal.coe_zero,sub_zero] at h
  refine h.trans (chain_tail ht ?_)
  push_cast
  exact hk

private lemma score_clip (hc : Inputs μ P N B) (t : Time) (i : ℤ) (k : ℕ) (c : ℝ)
    {L : ℝ} (hL : 0 < L) :
    let Z := fun ω => readFlat t i (N ω,B ω) - c
    let Z' := fun ω => readFlat t i (restrictRows (ballRows i k) (N ω) (B ω)) - c
    ∀ᵐ ω ∂P, |Z ω - clipB L (Z' ω)| ≤ |Z ω|^4 / L^3 +
      2*L*(toMeasurable P (deep N t i k)).indicator (fun _ => 1) ω := by
  intro Z Z'
  filter_upwards [search_event hc.1] with ω hω
  by_cases h : ω ∈ deep N t i k
  · have hm := subset_toMeasurable P (deep N t i k) h
    rw [indicator_of_mem hm,mul_one]
    linarith only [abs_sub (Z ω) (clipB L (Z' ω)),abs_clipB hL.le (Z' ω),
      abs_le_trunc (x := Z ω) hL]
  · have e : Z ω = Z' ω := congrArg (· - c) (readFlat_local hω.1 h)
    rw [← e]
    exact le_add_of_le_of_nonneg (clip_err hL) (mul_nonneg (by positivity)
      (indicator_nonneg (fun _ _ => zero_le_one) _))

private lemma flat_proxy (hc : Inputs μ P N B) (r v : ℝ) (i : ℤ) :
    (fun ω => chordScore μ N B r 0 i ω - r*v) =ᵐ[P]
      fun ω => readFlat (chordTime μ r) i (N ω,B ω) - r*v := by
  filter_upwards [search_event hc.1] with ω hω
  rw [readFlat,scores_eq hω.1 hω.2]
  rfl

private lemma proxy_power (hc : Inputs μ P N B) {r v T : ℝ} (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (i : ℤ) :
    let Z := fun ω => readFlat (chordTime μ r) i (N ω,B ω) - r*v
    let M := scale μ P N B v T r
    Integrable (fun ω => |Z ω|^pe) P ∧ (∫ ω, |Z ω|^pe ∂P) ≤ 2*M^pe := by
  obtain ⟨hm,hb⟩ := flat_power hc hs hr hT i (p := pe) (by decide) (by norm_num [pe])
  have hi : Integrable (fun ω => |chordScore μ N B r 0 i ω - r*v|^pe) P := by
    simpa only [Real.norm_eq_abs] using hm.integrable_norm_pow (by decide)
  have he : (fun ω => |chordScore μ N B r 0 i ω - r*v|^pe) =ᵐ[P]
      fun ω => |readFlat (chordTime μ r) i (N ω,B ω) - r*v|^pe :=
    (flat_proxy hc r v i).mono fun _ h => congrArg (fun z : ℝ => |z|^pe) h
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans_le hb⟩

/-- The covariance cost of clearing the distant rows vanishes relative to M². -/
lemma far_covariance (hc : Inputs μ P N B) {v r T K δ : ℝ} (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (hδ : 0 < δ) (hK1 : 1 ≤ K) (hKδ : 54/δ ≤ K)
    (ht : 1 ≤ (chordTime μ r : ℝ)) (hlarge : K^2/δ ≤ (chordTime μ r : ℝ))
    {i j : ℤ} (hij : 2000 * (chordTime μ r : ℝ) ≤ |(j:ℝ)-i|) :
    let M := scale μ P N B v T r
    let F := fun a ω => chordScore μ N B r 0 a ω - r*v
    |covariance (F i) (F j) P| ≤ δ*M^2 := by
  intro M F
  let t := chordTime μ r
  let k := ⌈200 * (t:ℝ)⌉₊
  have hk : 200 * (t:ℝ) ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < 200*t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdis := ball_disjoint ht hk' (A := 2000) le_rfl (a := i) (b := j) (by
    rw [Int.cast_sub]
    exact hij)
  have hM : 0 < M := zero_lt_one.trans_le ((hs T (hr.trans hT)).2 r ⟨hr,hT⟩).2.2.1
  let L := K*M
  have hL : 0 < L := mul_pos (zero_lt_one.trans_le hK1) hM
  let Z := fun a ω => readFlat t a (N ω,B ω) - r*v
  let A := fun a ω => clipB L (readFlat t a (restrictRows (ballRows a k) (N ω) (B ω)) - r*v)
  have mz (a : ℤ) : Measurable (Z a) :=
    ((readFlat_meas t a).comp (hc.1.1.prodMk hc.2.1)).sub_const (r*v)
  have ma (a : ℤ) : Measurable (A a) := (clipB_meas L).comp
    (((readFlat_meas t a).comp (restrictRows_meas hc _)).sub_const (r*v))
  have ha : IndepFun (A i) (A j) P := (restrictRows_indep hc hdis).comp
    ((clipB_meas L).comp ((readFlat_meas t i).sub_const (r*v)))
    ((clipB_meas L).comp ((readFlat_meas t j).sub_const (r*v)))
  have ht' := zero_lt_one.trans_le ht
  have hp (a : ℤ) := deep_prob hc ht' a (k := k) (by linarith only [hk])
  have hi := proxy_power hc hs hr hT i
  have hj := proxy_power hc hs hr hT j
  have hcov := cov_trunc hL hM (mz i) (mz j) (ma i) (ma j)
    (measurableSet_toMeasurable _ _) (measurableSet_toMeasurable _ _)
    hi.1 hj.1 hi.2 hj.2 ha (fun _ => abs_clipB hL.le _) (fun _ => abs_clipB hL.le _)
    (score_clip hc t i k (r*v) hL) (score_clip hc t j k (r*v) hL) (hp i) (hp j)
  have he (a : ℤ) : F a =ᵐ[P] Z a := flat_proxy hc r v a
  have hc' : covariance (F i) (F j) P = covariance (Z i) (Z j) P := by
    rw [covariance,covariance,integral_congr_ae (he i),integral_congr_ae (he j)]
    refine integral_congr_ae ?_
    filter_upwards [he i,he j] with ω hi' hj'
    rw [hi',hj']
  rw [hc']
  exact hcov.trans (final_arith hK1 hKδ hδ hM rfl ht' rfl hlarge)

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
