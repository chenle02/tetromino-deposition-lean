/-
Le Chen. Unit (iii) AffineTails: nonnegativity, continuity and o(s^{3/4})
growth of m = affineMean, so the unit (iv) size lemmas apply directly.
-/
module

public import TetrominoDeposition.Speed.AffineTailsTarget
public import TetrominoDeposition.Speed.AffineTimesProof
public import TetrominoDeposition.Cell.LayerMoment
public import TetrominoDeposition.Cell.ScorePowerTail
public import TetrominoDeposition.Cell.MeanDuration
public import TetrominoDeposition.Cell.BlockDeviation
public import TetrominoDeposition.Cell.MeanHinge
public import TetrominoDeposition.Cell.VelocityClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

universe u

/-- Power tail bound at `a = |u| + 1`, `δ = 1/8`, `q = 2` with the constant
chosen before the model. Adapted from `Chord.score_power_tail` whose `C` is
chosen from `scoreDeficit` independently of the model. -/
lemma score_power_tail_uniform {α : unitInterval} (hα : 0 < (α : ℝ)) (u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type u) [MeasurableSpace S] (P : Measure S)
      [IsProbabilityMeasure P] (N : S → Counts) (B : S → Bits) (_h : MarkedClocks α P N B),
      ∀ (t : Time), 1 ≤ (t : ℝ) → ∀ w : ℝ, |w| < |u| + 1 →
      ∀ (z : ℤ) (x : ℝ), 0 < x →
        P.real {ω | x < |Chord.scoreError P N B t w z ω|} ≤
          (C * Chord.longScale (1 / 8) (t : ℝ) / x) ^ ((2 : ℝ)) := by
  obtain ⟨b, hb, hu⟩ := scoreDeficit α hα (|u| + 1) (by positivity)
  have hd : (0 : ℝ) < 1 / 8 := by norm_num
  have hLpos : 0 < Chord.logFactor (1 / 8) := Chord.logFactor_pos hd
  refine ⟨max (8 * gainBound α (|u| + 1) ^ 2 * ((2 : ℝ) + 1))
    (2 * b * Chord.logFactor (1 / 8)), ?_, ?_⟩
  · exact lt_max_of_lt_right (by positivity)
  · intro S _ P _ N B h t hs w hw z x hx
    obtain ⟨he, hf⟩ := (hu S P N B h w hw.le z t).2
    have ht := (scoreConcentration α hα (|u| + 1) (by positivity) S P N B h w hw.le z t).2
    refine Chord.tail_shifted (q := (2 : ℝ)) (by norm_num)
      (gainBound_ge α (by positivity : (0 : ℝ) ≤ |u| + 1)) hs
      (Chord.long_one hd hs) (Chord.long_time hd hs)
      (le_max_left _ _) he ?_ ht hx
    have hg := zero_lt_one.trans_le (Chord.long_one hd hs)
    exact le_trans (b := (2 * b * Chord.logFactor (1 / 8)) *
      Chord.longScale (1 / 8) (t : ℝ))
      (by linarith only [hf, mul_le_mul_of_nonneg_left (Chord.bias_long hd hs) hb.le])
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le)

/-- Model-independent L¹ bound on the absolute score error at slope `u`, site 0. -/
lemma scoreError_l1_uniform {α : unitInterval} (hα : 0 < (α : ℝ)) (u : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (S : Type u) [MeasurableSpace S] (P : Measure S)
      [IsProbabilityMeasure P] (N : S → Counts) (B : S → Bits) (_h : MarkedClocks α P N B),
      ∀ (t : Time), 1 ≤ (t : ℝ) →
        (∫ ω, |Chord.scoreError P N B t u 0 ω| ∂P) ≤ C₀ * (t : ℝ) ^ ((5 : ℝ) / 8) := by
  obtain ⟨C, hC, htail⟩ := score_power_tail_uniform hα u
  refine ⟨2 * C, by positivity, fun S _ P _ N B h t ht => ?_⟩
  have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le one_pos ht
  have hLpos : 0 < Chord.longScale (1 / 8) (t : ℝ) := by
    rw [Chord.longScale]
    exact Real.rpow_pos_of_pos htpos _
  have hCpos : 0 < C * Chord.longScale (1 / 8) (t : ℝ) := mul_pos hC hLpos
  have htail' : ∀ r : ℝ, C * Chord.longScale (1 / 8) (t : ℝ) < r →
      P.real {ω | r < |Chord.scoreError P N B t u 0 ω|} ≤
        1 * (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 * r ^ (-2 : ℝ) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans hCpos hr
    have h1 := htail S P N B h t ht u
      (by rw [abs_lt]; constructor <;> linarith [le_abs_self u, neg_le_abs u]) 0 r hr0
    have he : (C * Chord.longScale (1 / 8) (t : ℝ) / r) ^ ((2 : ℝ)) =
        1 * (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 * r ^ (-2 : ℝ) := by
      have hh : r ^ (-2 : ℝ) = 1 / r ^ 2 := by simp [Real.rpow_neg hr0.le]
      rw [Real.rpow_two]
      calc (C * Chord.longScale (1 / 8) (t : ℝ) / r) ^ 2
          = (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 / r ^ 2 := by
            rw [div_eq_mul_inv, mul_pow]; ring
        _ = (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 * (1 / r ^ 2) := by ring
        _ = 1 * (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 * (1 / r ^ 2) := by ring
        _ = 1 * (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 * r ^ (-2 : ℝ) :=
            congrArg (fun z => 1 * (C * Chord.longScale (1 / 8) (t : ℝ)) ^ 2 * z) hh.symm
    exact h1.trans (le_of_eq he)
  have hi_int : Integrable (fun ω => Chord.scoreError P N B t u 0 ω) P := by
    have h0 := Competition.score_int h t 0 u
    exact (h0.sub (integrable_const ((t : ℝ) * velocity P N (marks ∘ B) u))).congr
      (Eventually.of_forall fun ω => by simp [Chord.scoreError])
  obtain ⟨_, hval⟩ := Chord.layer_moment (μ := P)
    (Y := fun ω => |Chord.scoreError P N B t u 0 ω|) (p := (1 : ℝ))
    (C := C * Chord.longScale (1 / 8) (t : ℝ))
    hi_int.abs.aemeasurable (fun ω => abs_nonneg _)
    (by rw [probReal_univ]) hCpos htail'
  calc (∫ ω, |Chord.scoreError P N B t u 0 ω| ∂P)
      ≤ 2 * 1 * (C * Chord.longScale (1 / 8) (t : ℝ)) := hval
    _ = (2 * C) * (t : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [Chord.longScale, show (1 : ℝ) / 2 + 1 / 8 = 5 / 8 by norm_num]
        ring

lemma affineScore_zero_eq {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) (u ν : ℝ) (y : ℤ) (s : Time) (ω : S) :
    affineScore P N B u ν 0 y s ω = Chord.scoreError P N B s u y ω := by
  simp [affineScore, Chord.scoreError]

lemma affineMean_eq_scoreError {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) (u : ℝ) (j : ℝ) :
    affineMean P N B u j = ∫ ω, |Chord.scoreError P N B j.toNNReal u 0 ω| ∂P := by
  unfold affineMean
  congr 1
  funext ω
  exact congrArg abs (affineScore_zero_eq P N B u 0 (0 : ℤ) j.toNNReal ω)

lemma affineMean_nonneg {S : Type*} [MeasurableSpace S] (P : Measure S)
    (N : S → Counts) (B : S → Bits) (u : ℝ) :
    ∀ s : ℝ, 0 ≤ s → 0 ≤ affineMean P N B u s := by
  intro s _
  exact integral_nonneg fun ω => abs_nonneg _

/-- From a uniform `scoreError` L¹ bound, derive `m(j) ≤ C₀ j^{5/8}` for `j ≥ 1`. -/
lemma affineMean_le_rpow_of_l1 {S : Type*} [MeasurableSpace S] {P : Measure S}
    {N : S → Counts} {B : S → Bits} (u C₀ : ℝ)
    (hC : ∀ (t : Time), 1 ≤ (t : ℝ) →
      (∫ ω, |Chord.scoreError P N B t u 0 ω| ∂P) ≤ C₀ * (t : ℝ) ^ ((5 : ℝ) / 8))
    {j : ℝ} (hj : (1 : ℝ) ≤ j) :
    affineMean P N B u j ≤ C₀ * j ^ ((5 : ℝ) / 8) := by
  have hj0 : (0 : ℝ) ≤ j := le_trans one_pos.le hj
  have hcoef : ((j.toNNReal : Time) : ℝ) = j := Real.coe_toNNReal j hj0
  rw [affineMean_eq_scoreError]
  refine (hC j.toNNReal (by rw [hcoef]; exact hj)).trans (le_of_eq ?_)
  rw [hcoef]

/-- Uniform Lipschitz bound for m on [0, ∞): the constant depends on α, u only. -/
lemma affineMean_abs_sub_le {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B) (u : ℝ) :
    ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |affineMean P N B u x - affineMean P N B u y| ≤
        (gainBound α |u| + 96 * Real.exp 1 * (1 + |u|)) * |x - y| := by
  have hv_spec := (commonVelocity (cellLaw α) (cell_interacts hα) S P N (marks ∘ B) (cell_inputs h)).2.2.2.2 u
  have hV : |velocity P N (marks ∘ B) u| ≤ 96 * Real.exp 1 * (1 + |u|) := by
    rw [abs_of_pos (lt_of_lt_of_le one_pos hv_spec.1)]
    exact hv_spec.2
  set V := 96 * Real.exp 1 * (1 + |u|) with hV_def
  set G := gainBound α |u| with hG_def
  have hG1 : 1 ≤ G := gainBound_ge α (abs_nonneg u)
  have hmono := fromZero_mono (cell_inputs h) .output u 0
  have him : ∀ r : ℝ, Integrable (fun ω =>
      scoreFromZero N (marks ∘ B) .output u 0 r.toNNReal ω) P :=
    fun r => Competition.score_int h r.toNNReal 0 u
  have habs_int : ∀ r : ℝ, Integrable (fun ω =>
      |scoreFromZero N (marks ∘ B) .output u 0 r.toNNReal ω -
        (r : ℝ) * velocity P N (marks ∘ B) u|) P := by
    intro r
    exact ((him r).sub (integrable_const _)).abs
  have hmean_eq : ∀ r : ℝ, 0 ≤ r → affineMean P N B u r =
      ∫ ω, |scoreFromZero N (marks ∘ B) .output u 0 r.toNNReal ω -
        (r : ℝ) * velocity P N (marks ∘ B) u| ∂P := by
    intro r hr
    unfold affineMean
    congr 1
    funext ω
    simp [affineScore, Real.coe_toNNReal r hr]
  have hpair : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      |affineMean P N B u y - affineMean P N B u x| ≤ (G + V) * (y - x) := by
    intro x y hx0 hxy
    have hy0 : (0 : ℝ) ≤ y := hx0.trans hxy
    have htxy : x.toNNReal ≤ y.toNNReal := Real.toNNReal_le_toNNReal hxy
    have hxsub : (∫ ω, |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
        scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω| ∂P) ≤ G * (y - x) := by
      have hsub_eq : (∫ ω, |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω| ∂P) =
          (∫ ω, scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω ∂P) -
          ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω ∂P := by
        rw [← integral_sub (him y) (him x)]
        apply integral_congr_ae
        filter_upwards [hmono] with ω hω
        exact abs_of_nonneg (sub_nonneg.mpr (hω htxy))
      rw [hsub_eq]
      have hsd := site_duration (U := |u|) h hα le_rfl 0 hx0 hxy
      simp only [readMean, scoreProfile] at hsd
      exact hsd
    have hpt : ∀ ω,
        abs (|scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
            (y : ℝ) * velocity P N (marks ∘ B) u| -
          |scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω -
            (x : ℝ) * velocity P N (marks ∘ B) u|) ≤
        |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω| + (y - x) * V := by
      intro ω
      have h1 := abs_abs_sub_abs_le
        (scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          (y : ℝ) * velocity P N (marks ∘ B) u)
        (scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω -
          (x : ℝ) * velocity P N (marks ∘ B) u)
      have h2 : (scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          (y : ℝ) * velocity P N (marks ∘ B) u) -
          (scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω -
          (x : ℝ) * velocity P N (marks ∘ B) u) =
          (scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
            scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω) -
            ((y : ℝ) - x) * velocity P N (marks ∘ B) u := by
        ring
      rw [h2] at h1
      have h3 := abs_sub
        (scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω)
        (((y : ℝ) - x) * velocity P N (marks ∘ B) u)
      have h4 : |((y : ℝ) - x) * velocity P N (marks ∘ B) u| =
          (y - x) * |velocity P N (marks ∘ B) u| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hxy)
      linarith
    have hsubi : Integrable (fun ω =>
        |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω|) P :=
      ((him y).sub (him x)).abs
    have hintR : Integrable (fun ω =>
        |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω| + (y - x) * V) P :=
      hsubi.add (integrable_const _)
    have hintL : Integrable (fun ω =>
        abs (|scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
            (y : ℝ) * velocity P N (marks ∘ B) u| -
          |scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω -
            (x : ℝ) * velocity P N (marks ∘ B) u|)) P :=
      ((habs_int y).sub (habs_int x)).abs
    have hmonoI := integral_mono hintL hintR hpt
    have hsub_int : (∫ ω,
        |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          (y : ℝ) * velocity P N (marks ∘ B) u| -
        |scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω -
          (x : ℝ) * velocity P N (marks ∘ B) u| ∂P) =
        affineMean P N B u y - affineMean P N B u x := by
      rw [integral_sub (habs_int y) (habs_int x), ← hmean_eq x hx0, ← hmean_eq y hy0]
    have habsI := abs_integral_le_integral_abs (μ := P) (f := fun ω =>
      |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
        (y : ℝ) * velocity P N (marks ∘ B) u| -
      |scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω -
        (x : ℝ) * velocity P N (marks ∘ B) u|)
    rw [hsub_int] at habsI
    have hintRval : (∫ ω,
        |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω| + (y - x) * V ∂P) =
        (∫ ω, |scoreFromZero N (marks ∘ B) .output u 0 y.toNNReal ω -
          scoreFromZero N (marks ∘ B) .output u 0 x.toNNReal ω| ∂P) + (y - x) * V := by
      rw [integral_add hsubi (integrable_const _)]
      simp
    rw [hintRval] at hmonoI
    nlinarith [hxsub]
  intro x hx y hy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rcases le_total x y with hxy | hyx
  · have h1 := hpair hx0 hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_sub_comm (affineMean P N B u x) (affineMean P N B u y)]
    linarith
  · have h1 := hpair hy0 hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1

/-- The three `m` hypotheses required by the unit (iv) lemmas. -/
lemma affineMean_props {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type*}
    [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} (h : MarkedClocks α P N B) (u : ℝ) :
    (∀ s : ℝ, 0 ≤ s → 0 ≤ affineMean P N B u s) ∧
    ContinuousOn (affineMean P N B u) (Set.Ici 0) ∧
    Tendsto (fun s : ℝ => affineMean P N B u s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
  refine ⟨affineMean_nonneg P N B u, ?_, ?_⟩
  · have hL0 : 0 ≤ gainBound α |u| + 96 * Real.exp 1 * (1 + |u|) := by
      have hG1 := gainBound_ge α (abs_nonneg u)
      have he1 : (0 : ℝ) ≤ 96 * Real.exp 1 * (1 + |u|) := by positivity
      linarith
    let K : NNReal := ⟨gainBound α |u| + 96 * Real.exp 1 * (1 + |u|), hL0⟩
    have hL := affineMean_abs_sub_le hα h u
    have hlip : LipschitzOnWith K (affineMean P N B u) (Set.Ici (0 : ℝ)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq, Real.dist_eq]
      exact hL x hx y hy
    exact hlip.continuousOn
  · obtain ⟨C₀, hC₀, hC⟩ := scoreError_l1_uniform hα u
    have hg : Tendsto (fun s : ℝ => (2 * C₀) * s ^ (-((1 : ℝ) / 8))) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (2 * C₀)
      simpa using h0
    apply squeeze_zero' _ _ hg
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 ≤ s := le_trans one_pos.le hs
      exact div_nonneg (affineMean_nonneg P N B u s hs0) (Real.rpow_nonneg hs0 _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs
      have h1 : affineMean P N B u s ≤ C₀ * s ^ ((5 : ℝ) / 8) :=
        affineMean_le_rpow_of_l1 u C₀ (hC S P N B h) hs
      have h2 : affineMean P N B u s / s ^ ((3 : ℝ) / 4) ≤
          (C₀ * s ^ ((5 : ℝ) / 8)) / s ^ ((3 : ℝ) / 4) := by
        gcongr
      have h3 : (C₀ * s ^ ((5 : ℝ) / 8)) / s ^ ((3 : ℝ) / 4) =
          C₀ * s ^ (-((1 : ℝ) / 8)) := by
        calc C₀ * s ^ ((5 : ℝ) / 8) / s ^ ((3 : ℝ) / 4) =
              C₀ * (s ^ ((5 : ℝ) / 8) / s ^ ((3 : ℝ) / 4)) := by ring
          _ = C₀ * s ^ (((5 : ℝ) / 8) - ((3 : ℝ) / 4)) := by rw [← Real.rpow_sub hs0]
          _ = C₀ * s ^ (-((1 : ℝ) / 8)) := by
              rw [show ((5 : ℝ) / 8) - ((3 : ℝ) / 4) = -((1 : ℝ) / 8) by norm_num]
      have hmul : C₀ * s ^ (-((1 : ℝ) / 8)) ≤ (2 * C₀) * s ^ (-((1 : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs0.le _)
      linarith

end AffineTails
end TetrominoDeposition.Speed
