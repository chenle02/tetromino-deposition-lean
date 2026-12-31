/-
Le Chen. The age and horizon estimates with constants common to all
fractions 0 < α ≤ 1. The proofs are those of Ages/PathProof, ..., Ages/StationaryBounds; they
choose every constant before the realization, so the fraction can be dropped. The one
compactness argument at a fixed fraction, band_curvature, is replaced by the hypothesis
CurvatureBand (F5). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AllHorizons
public import TetrominoDeposition.Ages.FlatRatios
public import TetrominoDeposition.Ages.StationaryBounds
public import TetrominoDeposition.Mix.CurvatureTarget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.AgesAll

open Ages Ages.Diagram Graphical

universe v

/-- A property of the diagram at every fraction 0 < α ≤ 1. -/
def AllFractions (P : ∀ {Ω : Type v} [MeasurableSpace Ω], Diagram Ω → Prop) : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω), P X

/-- `Ages.TestInput` with common constants. -/
def UniformTestInput (a : ℝ) : Prop :=
  LineInput.{v} ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    AllFractions.{v} fun X => X.KernelInput ∧ X.Quantiles a ∧ X.ScoreBounds a c C

/-- `Ages.AgeInput` with common constants. -/
def UniformAgeInput (a γ : ℝ) : Prop :=
  UniformTestInput.{v} a ∧ ∃ C J : ℝ, 0 < C ∧ 0 < J ∧
    AllFractions.{v} fun X => X.NoiseInput J ∧ X.SpeedInput a γ C ∧ X.GradientInput a C

/-- `Ages.FlatInput` with common constants. -/
def UniformFlatInput : Prop :=
  ∃ c t₀ : ℝ, 0 < c ∧ 1 ≤ t₀ ∧
    AllFractions.{v} fun X => X.StationaryInput ∧ X.InitialGrowth c t₀

/-- `Ages.AllHorizons` with common constants. -/
def UniformHorizons (a cap : ℝ) : Prop :=
  ∀ θ ∈ Ioo (0:ℝ) (1/4), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    AllFractions.{v} fun X => X.Horizons a θ cap c C

/-- What the ages chain reads from F5: for each step below a, a lower bound for the curvature on
[-a, a] that is common to all fractions. -/
def CurvatureBand (a : ℝ) : Prop :=
  ∀ cap ∈ Ioo (0:ℝ) a, ∃ δ : ℝ, 0 < δ ∧
    AllFractions.{v} fun X => ∀ u : ℝ, |u| ≤ a → δ ≤ X.curvature u cap

/-- F5 gives the bound for every a up to half of its radius. -/
lemma curvature_band (h : UniformCurvature.{v}) :
    ∃ H : ℝ, 0 < H ∧ ∀ a : ℝ, a ≤ H/2 → CurvatureBand.{v} a := by
  obtain ⟨H,hH,hu⟩ := h
  refine ⟨H,hH,fun a ha cap hcap => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := hu cap hcap.1 (by linarith only [hcap.2,ha,hH])
  exact ⟨δ,hδ,fun Ω _ X u hu' => hd Ω X u (by linarith only [hu',hcap.2,ha])⟩

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β s d ε Q L R m ζ : ℝ}

theorem conditionalPathTest {a : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : UniformTestInput.{v} a) :
    ∃ η A c C : ℝ, η ∈ Ioo (0:ℝ) 1 ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧
      AllFractions.{v} fun X => X.PathTest a η A c C := by
  obtain ⟨h,c,C,_,hC,hs⟩ := hi
  obtain ⟨δ,hδ,N,hN,hd,hδN,hcost⟩ := crossBudget (crossSum_pos zero_lt_one)
  obtain ⟨A,hA,hexp,hpre⟩ := low_prefix_choice.{v}
  obtain ⟨D,hD,hdec⟩ := chainCost_decay
  have hn : 10 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N:ℝ) := by linarith only [hn]
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hn'
  have hap : 0 < A := by linarith only [hA]
  have hδ₄ := pow_pos hδ.1 4
  have he : δ^4/2 ∈ Ioo (0:ℝ) 1 := by
    have hle := pow_le_one₀ hδ.1.le hδ.2.le (n := 4)
    constructor <;> linarith only [hδ₄,hle]
  refine ⟨δ^4/2,D*N,(2*A*N)⁻¹,Real.exp 6,he,mul_pos hD hNp,by positivity,Real.exp_pos _,?_⟩
  intro Ω _ X u hu r hr l hl H hH ht
  obtain ⟨hk,hq,hb⟩ := hs Ω X
  have hr' := zero_lt_one.trans_le hr
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨ξ,hz,hbox⟩ := box_estimate h hk hq hb ht ha.2 hu hl hr' hH hδ hd
    (by linarith only [hδ₄]) hN hδN hcost
  have hB : 0 < (N:ℝ)*H := mul_pos hNp hH'
  have hlow := low_bound h hk ht hH' hl.1 (le_mul_of_one_le_left hH'.le hn') hbox
    hA hexp (hpre X hk hl.1 hB hbox)
  rw [mul_assoc D]
  exact ⟨chain_curvature h hk hb hC hbox hr' hl hB hu hdec,ξ,hz,
    tail_units h hk hH' hl.1 (by linarith only [hA]) hn' hbox hlow⟩

theorem horizon_choices {a γ : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : UniformAgeInput.{v} a γ) :
    ∃ cap ∈ Ioo (0:ℝ) a, ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      AllFractions.{v} fun X => X.Choices a cap k K := by
  obtain ⟨η,A,c',C',hη,hA,hc',hC',htest⟩ := conditionalPathTest ha hi.1
  obtain ⟨⟨h,c,C,hc,hC,hs⟩,V,J,_,_,hv⟩ := hi
  let M := max 2 (4*shortfallConstant a c C V)
  have hM : 2 ≤ M := le_max_left _ _
  obtain ⟨N,L,cap,hN,hMN,he,he',hL,hNL,hAL,hcap,hLc⟩ :=
    choice_scales ha.1 hM hη.1 hA
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc₀ := div_pos hc' (zero_lt_one.trans_le hn)
  have hC₀ := add_pos hC' (Real.exp_pos c')
  obtain ⟨k,K,hk,hK,hk',hK',hpair⟩ := choice_constants.{v} hη.1
    (show 1 ≤ L by linarith only [hL]) hc₀ hC₀
  refine ⟨cap,hcap,k,K,hk,hK,?_⟩
  intro Ω _ X u hu θ hθ T P had r hr
  obtain ⟨hkern,_,hb⟩ := hs Ω X
  have hspeed := (hv Ω X).2.1
  have ht := htest Ω X
  have hm := admit_moments hkern hb hspeed hc hC hu hθ had hr hM (le_max_right _ _)
  obtain ⟨hD,hl,hg,htight,_,_⟩ := local_scales (θ := θ) hb hspeed hu hcap.1 had.1 hr
  have hl' : X.localSlope u θ cap T P r ∈ Ioc (0:ℝ) 1 :=
    ⟨hl,hg.1.1.2.trans (by linarith only [hcap.2,ha.2])⟩
  obtain ⟨ξ,hz,hξ⟩ := admissible_tails h hkern hb ht hu hm hr.1 hl' hD hg.1.2 hN
    hMN he hc' hC'
  refine ⟨⟨ξ,hz,hξ.weaken hk' hC₀.le hK'⟩,fun hlt => ?_⟩
  have hw := (one_le_div hl).mpr (hl'.2.trans hD)
  refine hpair X h hkern hξ hl (zero_le_one.trans hr.1) (zero_lt_one.trans_le hD) hw hn ?_
  exact large_gain h hspeed hu ht hm hr.1 hl hD (htight hlt) hn hMN he' hL hNL hAL
    ((mul_le_mul_of_nonneg_left hlt.le (by linarith only [hL])).trans hLc)

lemma last_intervals (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (θ : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ AllFractions.{v} fun X => X.LastIntervals a θ cap k K A B := by
  obtain ⟨⟨h,c,C,hc',hC,hb⟩,M,H,_,hH,hv⟩ := hi
  let Q := max (2*K) (max (1/cap) ((48*H+1+4*C*Real.sqrt H)/H))
  have hQ : 2*K ≤ Q := le_max_left _ _
  obtain ⟨A,L,hA,hL,ht⟩ := last_pieces.{v} hc hK (mul_pos zero_lt_two hK)
  obtain ⟨E,hE,he⟩ := search_full_lower.{v} ha hc' hC ((mul_pos zero_lt_two hK).trans_le hQ)
  refine ⟨max A E,max L (Real.exp 6),lt_max_of_lt_left (zero_lt_one.trans_le hA),
    lt_max_of_lt_left hL,?_⟩
  intro Ω _ X u T P r hu ho had hr p hp
  obtain ⟨hk,_,hs⟩ := hb Ω X
  obtain ⟨hn,hs',_⟩ := hv Ω X
  obtain ⟨hD,hl,hg,htight,_,_⟩ := local_scales (θ := θ) hs hs' hu hcap.1 had.1 hr
  have hd := zero_lt_one.trans_le hD
  have hr' := zero_le_one.trans hr.1
  rcases le_total (X.budget u θ T P r) r with hle|hle
  · obtain ⟨ξ,_,hξ⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
    have hp' : p ≤ 2*K*r := by linarith only [hp.2,mul_le_mul_of_nonneg_left hle hK.le]
    exact ⟨_,(ht h hk hξ hr' hl hd hp.1 hp').weaken hd.le (le_max_left _ _) (le_max_left _ _)⟩
  have h₁ : 1/cap ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ := noise_floor hk hs hs' hn ha.1 hH hC u
  have hv' : -Q ≤ X.speed u := (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))).trans h₂
  have hcap' := hcap.2.le.trans (ha.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hp' : p ≤ Q*X.budget u θ T P r := by
    linarith only [hp.2,mul_le_mul_of_nonneg_left hle hK.le,mul_le_mul_of_nonneg_right hQ hd.le]
  have hh : X.localSlope u θ cap T P r = cap := by
    refine hg.1.1.2.antisymm (hg.2 ⟨⟨hcap.1.le,le_rfl⟩,?_⟩)
    exact (mul_le_of_le_one_right hr' ((curvature_le hs' u hcap.1.le).trans hcap')).trans hle
  rw [hh]
  exact ⟨_,((he h hk hs hu hv' hcap.1 hcap' h₁ hD hp.1 hp').last hcap.1 hd hE).weaken
    hd.le (le_max_right _ _) (le_max_right _ _)⟩

lemma later_profile (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4))
    (hQ : 1 ≤ Q) (he : 0 < ε) (hb : β ∈ Ioc (0:ℝ) (1/4)) :
    ∃ U : ℝ, 1 ≤ U ∧ AllFractions.{v} fun X => X.LaterProfile a θ cap k K Q ε β U := by
  obtain ⟨A,B,hA,hB,hf⟩ := last_intervals hi ha hcap hc hK θ
  obtain ⟨n,U,hn,hU,hn'⟩ := cone_params hθ.1 he hb.1 hA hB hK hQ
  obtain ⟨⟨h,_,_,_,_,hs⟩,_,_,_,_,hv⟩ := hi
  refine ⟨U,hU,?_⟩
  intro Ω _ X u T P r hu ho had hr hq hU' t ht hF m
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  have hv' := (hv Ω X).2.1
  have hp := zero_lt_one.trans_le hr.1
  have hD := zero_lt_one.trans_le (hU.trans hU')
  have hnr := (hn' hp hD one_pos hD hq hU' rfl (by
    rw [one_mul]; exact le_mul_of_one_le_left hD.le (by exact_mod_cast hn)) hF).1
  obtain ⟨hr',_,he',_,hl',hw,_⟩ := fraction_scales hs' hv' hu hcap.1 hθ had.1 hr hn hnr
  have hl := (ho P had.1 r hr).1
  obtain ⟨hd,hl₁,_,_,hw',_⟩ := local_scales (θ := θ) hs' hv' hu hcap.1 had.1 hr'
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hn' hp hD hl hw' hq hU' he' hw hF
  have hst := ((ho P had.1 _ hr').2.2.2.2.2 had).2.2
  have hβ := mul_le_mul_of_nonneg_right hb.2 hl.le
  have h' := cone_bound h hk hs' hu hl₁ (zero_lt_one.trans_le hd) hA hB
    (div_pos (mul_pos he hD) (by norm_num)) (mul_pos hb.1 hl)
    (by linarith only [hβ,hl',hl]) hst (hf Ω X hu ho had hr') (h₁.trans ht) h₂ h₃ h₄ m
  rwa [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h'

lemma small_scores (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4))
    (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hb : 0 < b) :
    ∃ R : ℝ, 1 ≤ R ∧ AllFractions.{v} fun X => X.SmallScores a θ cap k K Q A b R := by
  obtain ⟨⟨h,c,C,_,_,hs⟩,M,_,_,_,hv⟩ := And.intro hi.1 hi.2
  obtain ⟨U,Z,_,_,hf⟩ := fine_score.{v} hc hK hθ hcap.1 (half_pos hb) hA a c C γ M
  obtain ⟨ε,β,he,he',hβ,hsize⟩ := speed_fractions hA hb Z
  obtain ⟨W,hW,hl⟩ := later_profile hi ha hcap hc hK hθ hQ he hβ
  refine ⟨max W (Q*U),hW.trans (le_max_left _ _),?_⟩
  intro Ω _ X u T P r hu ho had hr hq hP z hz F hF
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  obtain ⟨hW',hU'⟩ := max_le_iff.mp hP
  have hQ' := zero_lt_one.trans_le hQ
  rcases le_total Z z with hZ|hZ
  · have hu' := le_of_mul_le_mul_left
      ((hU'.trans (budget_threshold (θ := θ) hs' hu hr (zero_lt_one.trans_le had.1)
        le_rfl).1).trans hq) hQ'
    exact hf h hk hs' (hv Ω X).2.1 hu had.1 hr hu' had ho z hZ F hF
  obtain ⟨hd,hf'⟩ := budget_threshold (θ := θ) hs' hu hr (zero_lt_one.trans_le hW) hW'
  have h₁ := hl Ω X hu ho had hr hq hd r le_rfl hf'
  have hz' := hsize.trans (le_mul_of_one_le_left (half_pos hb).le hz)
  rw [← mul_assoc]
  exact (cone_box (ho P had.1 r hr).1 (zero_lt_one.trans_le (hW.trans hd))
    hβ.1 h₁ he.le hz' F hF).trans (he'.trans (Real.exp_le_exp.mpr (neg_le_neg hZ)))

lemma small_deficit (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hQ : 1 ≤ Q) :
    ∃ R : ℝ, 1 ≤ R ∧ AllFractions.{v} fun X => X.SmallDeficit a θ cap k K Q R := by
  obtain ⟨A,hA,ht⟩ := fine_tail.{v} hc hK
  obtain ⟨V,hV,hv⟩ := chainCost_decay
  let b := min 1 (1/8/V)
  have hb : 0 < b := by unfold b; positivity
  have hb' : V*b ≤ 1/8 := (le_div_iff₀' hV).mp (min_le_right _ _)
  obtain ⟨R,hR,hr'⟩ := small_scores hi ha hcap hc hK hθ hQ hA hb
  obtain ⟨h,c,C,_,hC,hs⟩ := hi.1
  refine ⟨R,hR,?_⟩
  intro Ω _ X u T P r hu ho had hr hq hP
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  have hl := (ho P had.1 r hr).1
  obtain ⟨ξ,_,hξ⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
  have hD := budget_pos (θ := θ) hs' hu had.1 hr
  have hp := zero_lt_one.trans_le hr.1
  have hsmall := ht hk hξ hp hl hD hb (min_le_left _ _) (fine_score_deficit hs' hu hr had)
    (hr' Ω X hu ho had hr hq hP)
  have hA' := zero_lt_one.trans_le hA
  have he := full_speed h hk hs' hC hsmall hp (div_pos (mul_pos hl hb) hA')
    (mul_pos hb hD) (hu.trans (le_add_of_nonneg_right zero_le_one)) hv
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_right hb' hD.le]

lemma large_half (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ R : ℝ, 2 ≤ R ∧ AllFractions.{v} fun X => ∀ {u T : ℝ}, |u| ≤ a →
      X.OneHorizon k K u θ cap T → ∀ P, R ≤ P → X.Admissible u θ cap T P →
        X.Admissible u θ cap T (P/2) := by
  obtain ⟨h,c,C,hc',hC,hs⟩ := hi.1
  obtain ⟨M,H,_,_,hv⟩ := hi.2
  obtain ⟨Q,hQ,hq⟩ := loose_budget.{v} ha.1 hc' hC hcap.1 M
  obtain ⟨R,_,hR⟩ := small_deficit hi ha hcap hc hK hθ hQ
  obtain ⟨δ,hδ,hd⟩ := rise_small.{v} hc hK
  let β := min (δ/2) (1/4)
  have hβ : β ∈ Ioc (0:ℝ) (1/4) := ⟨by unfold β; positivity,min_le_right _ _⟩
  obtain ⟨U,hU,hu'⟩ := later_profile hi ha hcap hc hK hθ hQ (half_pos hδ) hβ
  refine ⟨max 8 (max R U),le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro Ω _ X u T hu ho P hP had
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  have hv' := (hv Ω X).2.1
  obtain ⟨h₁,h₂,h₃⟩ := (show 8 ≤ P ∧ R ≤ P ∧ U ≤ P by simpa only [max_le_iff] using hP)
  refine half_admit h hs' hv' hu hcap.1 (by linarith only [h₁]) had ?_
  intro r hr
  obtain ⟨hD,hl,_,_,hw,hw'⟩ := local_scales (θ := θ) hs' hv' hu hcap.1 had.1 hr
  rcases le_total (Q*r) (X.budget u θ T P r) with hq'|hq'
  · exact hq h hk hs' hv' hu hr.1 hq' hw.le hw'
  obtain ⟨hi',_,hj,_⟩ := admissible_at had hr
  have h₄ := small_loss hs' hu hr hi' h₁ (hR Ω X hu ho had hr hq' h₂)
  obtain ⟨hle,hf⟩ := budget_threshold (θ := θ) hs' hu hr (zero_lt_one.trans_le hU) h₃
  obtain ⟨ξ,_,ht⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
  have hm := ((hs'.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r
    (zero_le_one.trans hr.1)).2.1
  have he := hu' Ω X hu ho had hr hq' hle r le_rfl hf 0
  have hβ' : δ/2+β ≤ δ := by linarith only [show β ≤ δ/2 from min_le_left _ _]
  have hp := (cone_rise hl (zero_lt_one.trans_le hD) hβ.1 he hm hβ' hδ).trans
    (half_lt_self hδ).le
  have h₅ := hd hk ht (zero_le_one.trans hr.1) hl (zero_lt_one.trans_le hD) hj hp
  exact (add_le_add h₄ h₅).trans (by linarith only [hD])

theorem horizon_steer {a γ k K cap θ : ℝ}
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : UniformAgeInput.{v} a γ)
    (hc : 0 < k) (hK : 0 < K) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hf : AllFractions.{v} fun X => X.Choices a cap k K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ L : ℝ, 0 < L ∧ ∀ W : ℝ, L ≤ W →
      AllFractions.{v} fun X => ∀ u : ℝ, |u| ≤ a → ∀ T : ℝ, X.OneHorizon k W u θ cap T := by
  obtain ⟨⟨h,c,C,_,_,hs⟩,M,H,hM,hH,hi'⟩ := hi
  obtain ⟨P⟩ := steer_plan ha.1 hM hH hc hK hcap.1
  let L := max K (max (1+1/cap) (2*(P.C*steerSeries θ 0)))
  refine ⟨L,hK.trans_le (le_max_left _ _),?_⟩
  intro W hW Ω _ X u hu T A hA r hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hW
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨hk,_,hb⟩ := hs Ω X
  obtain ⟨hn,hv,_⟩ := hi' Ω X
  obtain ⟨hD,hl,hg,ht,hw,hb'⟩ := local_scales (θ := θ) hb hv hu hcap.1 hA hr
  have hd := zero_le_one.trans hD
  have hp := zero_le_one.trans hr.1
  refine ⟨hl,hg,ht,hb'.trans (mul_le_mul_of_nonneg_right h₃ (add_nonneg hp hd)),
    fun p h' => localWidth_ratio hb hv hu hcap.1 hθ hA hr h',fun had => ?_⟩
  obtain ⟨⟨ξ,hz,hξ⟩,ht'⟩ := hf Ω X u hu θ hθ T A had r hr
  refine ⟨⟨ξ,hz,hξ.weaken le_rfl hK.le h₁⟩,fun hh =>
    (ht' hh).weaken hw.le le_rfl hK.le h₁,?_⟩
  have hh : 1 ≤ X.localWidth u θ cap T A r :=
    (one_le_div hl).mpr (hg.1.1.2.trans ((show cap ≤ 1 by linarith only [hcap.2,ha.2]).trans hD))
  obtain ⟨t,ht,B,hB,j,hj⟩ := reach_round
    (steer_reach P h hk hn hb hv (hf Ω X) ha hM hH hc hcap hu hθ had hr 0) hh
  exact (steering_finish h hk ht.1 hw.le hB.1 ht.2 hB.2 j hj).weaken hp hd h₄

theorem horizon_multiplier (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ R : ℝ, 2 ≤ R ∧ AllFractions.{v} fun X => ∀ {u T : ℝ}, |u| ≤ a → 1 ≤ T →
      X.OneHorizon k K u θ cap T → ∀ W : ℝ, R ≤ W → X.Multiplier W u θ cap T := by
  obtain ⟨R,hR,hb⟩ := large_half hi ha hcap hc hK hθ
  obtain ⟨h,c,C,hc',hC,hs⟩ := hi.1
  obtain ⟨M,H,_,_,hv⟩ := hi.2
  refine ⟨R,hR,?_⟩
  intro Ω _ X u T hu hT ho W hW
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  have hv' := (hv Ω X).2.1
  obtain ⟨n,hn⟩ := least_dyadic (admit_large h hk hs' hv' hu hc' hC hcap.1 hT θ)
  have hP := (dyadic_bound hR (hb Ω X hu ho) hn).trans hW
  have had : X.Admissible u θ cap T (2^n) := hn.1
  exact ⟨n,hn,hP,terminal_scale hs' hv' hu hcap.1 hT had.1 hP⟩

lemma cut_test {ρ : ℝ} (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hQ : 1 ≤ Q) (hρ : 0 < ρ) :
    ∃ U : ℝ, 1 ≤ U ∧ AllFractions.{v} fun X => X.CutTest a θ cap k K Q ρ U := by
  obtain ⟨V,hV,hm⟩ := cut_moment.{v} hc hK
  obtain ⟨d,ε,z,β,hd,he,hz,hβ,hde,hb,htail⟩ := cut_parameters hρ hc hK hV
  let δ := min (d/3) (ε/3)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨W,hW,hw⟩ := later_profile hi ha hcap hc hK hθ hQ hδ hβ
  obtain ⟨h,c,C,_,_,hs⟩ := hi.1
  refine ⟨max W (3/(ε*δ)),hW.trans (le_max_left _ _),?_⟩
  intro Ω _ X u T P r hu ho had hr hq t ht hU hF
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  have hl := (ho P had.1 r hr).1
  obtain ⟨ξ,_,hξ⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
  have hD := budget_pos (θ := θ) hs' hu had.1 hr
  have hp := zero_le_one.trans hr.1
  have hi' := ((hs'.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r hp).1
  obtain ⟨hj,hj'⟩ := hm hk hξ hp hl hD hi'
  refine le_trans (cut_median hi' hD hV hd he hj hj' ?_) (mul_le_mul_of_nonneg_right hde hD.le)
  have h₀ := (cut_penalty hξ hp hl hD (hp.trans ht) hz hβ hk).trans htail
  have h₁ := hw Ω X hu ho had hr hq ((le_max_left _ _).trans hU) t ht
    (hF.trans (div_le_div_of_nonneg_left hD.le (zero_lt_one.trans_le hW)
      (le_max_left _ _))) (ξ*r)
  have h₂ := cut_shortfall h hs' hu (hp.trans ht) r (mul_pos hδ hD)
  refine cut_compare h hk hp ht ?_ (h₂.trans ?_) (h₁.trans (min_le_right _ _)) h₀
  · linarith only [mul_le_mul_of_nonneg_right hb hD.le,
      mul_le_mul_of_nonneg_right (show δ ≤ d/3 from min_le_left _ _) hD.le]
  · rw [div_le_iff₀ (mul_pos hδ hD)]
    refine hF.trans ((div_le_div_of_nonneg_left hD.le
      (by positivity : 0 < 3/(ε*δ)) (le_max_right _ _)).trans_eq ?_)
    field_simp

theorem cut_envelope {L : ℝ} (hi : UniformAgeInput.{v} a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hL : 1 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ AllFractions.{v} fun X => ∀ {u T : ℝ}, |u| ≤ a → 1 ≤ T →
      X.OneHorizon k K u θ cap T → X.Multiplier L u θ cap T → ∀ t : ℝ, T ≤ t →
        X.envelope u θ T ≤ R*T^θ*(1+X.fluct t u) := by
  obtain ⟨_,c,C,_,hC,hs⟩ := hi.1
  have hQ := one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_right hC.le)
  have hl := zero_lt_one.trans_le hL
  obtain ⟨U,hU,htest⟩ := cut_test hi ha hcap hc hK hθ hQ (by positivity : 0 < 1/(2*L))
  have hU' := zero_lt_one.trans_le hU
  refine ⟨U+2*L,by positivity,?_⟩
  intro Ω _ X u T hu hT ho hm t ht
  obtain ⟨n,hn,hp,_⟩ := hm
  have had : X.Admissible u θ cap T (2^n) := hn.1
  obtain ⟨r,hr,he,hq,hb⟩ := cut_peak (hs Ω X).2.2 hu hC hT had.1 hp hθ.1
  have hf := cut_peak_finish hL hU (X.fluct_nonneg r u) (X.fluct_nonneg t u)
    (he.le.trans (mul_le_mul_of_nonneg_right hp (add_nonneg zero_le_one (X.fluct_nonneg r u))))
    (htest Ω X hu ho had hr hq t (hr.2.trans ht))
  exact hb.trans ((mul_le_mul_of_nonneg_left hf
    (Real.rpow_nonneg (zero_le_one.trans hT) θ)).trans_eq (by ring))

lemma common_bound (hi : UniformAgeInput.{v} a γ) (hκ : CurvatureBand.{v} a)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hL : 1 ≤ L) :
    ∃ b H : ℝ, 0 < b ∧ 0 < H ∧ ∀ᶠ T : ℝ in atTop, AllFractions.{v} fun X =>
      ∀ u : ℝ, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Multiplier L u θ cap T →
      ∃ N : ℕ, 1 ≤ N ∧ k/8*X.width u θ cap T ≤ N ∧ (N:ℝ) ≤ k/4*X.width u θ cap T ∧
        X.CommonBound u T b (H*X.envelope u θ T) N := by
  obtain ⟨δ,hδ,hcur⟩ := hκ cap hcap
  obtain ⟨b,H,hb,hH,hp⟩ := reversal_pieces.{v} hc hK
  obtain ⟨h,c,C,_,hC,hs⟩ := hi.1
  obtain ⟨M,_,_,_,hv⟩ := hi.2
  refine ⟨b,H*L,hb,mul_pos hH (zero_lt_one.trans_le hL),?_⟩
  filter_upwards [common_scale.{v} hC hL hcap.1 (by linarith only [hcap.2,ha.2])
    hδ hc hθ a c γ M, eventually_ge_atTop (1:ℝ)] with T hT ht
  intro Ω _ X u hu ho hm
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  obtain ⟨n,hn,hpl,_⟩ := hm
  have had : X.Admissible u θ cap T (2^n) := hn.1
  obtain ⟨N,hN,hl,hu',hd⟩ := hT hs' (hv Ω X).2.1 hu (hcur Ω X u hu) had.1 hpl
  refine ⟨N,hN,hl,hu',?_⟩
  intro z hz j hj hjq
  obtain ⟨hdiv,hcut,hjN,hD⟩ := hd j hj hjq
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hr : T/(j:ℝ) ∈ Icc 1 T := ⟨hdiv,div_le_self (zero_le_one.trans ht) hj'⟩
  have hh := ho _ had.1 _ hr
  have ht' := (hh.2.2.2.2.2 had).2.1 hcut
  have hpos := budget_pos (θ:=θ) hs' hu had.1 hr
  have hw : 0 < X.localWidth u θ cap T (2^n) (T/j) := div_pos hpos hh.1
  have he := hp h hk (zero_le_one.trans hdiv) hz hpos hw ht' j N hjN
  rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hj').ne'] at he
  refine le_trans (measureReal_mono (compl_subset_compl.mpr
    (X.reversal_mono z T u N ?_))) he
  rw [mul_assoc H L]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hH.le) (Nat.cast_nonneg _)

theorem compare_gradient (hi : UniformAgeInput.{v} a γ) (hκ : CurvatureBand.{v} a)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hL : 1 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ AllFractions.{v} fun X => ∀ {u T : ℝ}, |u| ≤ a → 1 ≤ T →
      X.OneHorizon k K u θ cap T → X.Multiplier L u θ cap T → ∀ t : ℝ, T ≤ t →
        X.ageDistance u t T ≤ R*X.slope u θ cap T := by
  obtain ⟨b,D,hb,hD,hcom⟩ := common_bound hi hκ ha hcap hc hK hθ hL
  obtain ⟨h,c,C,hc',hC,hs⟩ := hi.1
  obtain ⟨M,_,hM,_,hv⟩ := hi.2
  have hc₀ := hcap.1
  let W := k/4*((1+C)/cap+1)
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨A,hA,htrial⟩ := trial_average.{v} hc' hC hM hW hb hD a θ
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hcom.and htrial)
  have hL' := zero_lt_one.trans_le hL
  refine ⟨max ((4*L+2*A)/(k/8)) (2*M*(1/cap+S)),lt_max_of_lt_left (by positivity),?_⟩
  intro Ω _ X u T hu hT ho hm t ht
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  obtain ⟨_,hv',hg⟩ := hv Ω X
  have hh : 0 < X.slope u θ cap T :=
    cutoff_pos hv' hc₀ (zero_lt_one.trans_le hT) (envelope_pos hs' hu hT) u
  rcases le_total T S with ht'|ht'
  · exact (small_gradient h hs' hv' hg hu hc₀ hθ.1 hT ht ht').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
  obtain ⟨h₁,h₂⟩ := hS T ht'
  obtain ⟨N,hN,hl,hu',hbound⟩ := h₁ Ω X u hu ho hm
  have hN' : (N:ℝ) ≤ W*T := by
    unfold W
    rw [mul_assoc]
    exact hu'.trans (mul_le_mul_of_nonneg_left (width_linear hs' hv' hu hc₀ hθ.2 hT)
      (by positivity))
  have he := (Real.one_le_rpow hT hθ.1.le).trans (envelope_lower hs' hu hT)
  have hd := h₂ h hk hs' hg hu hT hN hN' he hbound
  exact (gradient_reduce h hs' hv' hg hu hT ht hc₀ hc hl hm hd).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)

theorem all_horizons {a γ : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : UniformAgeInput.{v} a γ) (hκ : CurvatureBand.{v} a) :
    ∃ cap ∈ Ioo (0:ℝ) a, UniformHorizons.{v} a cap := by
  obtain ⟨cap,hcap,k,K,hk,hK,hf⟩ := horizon_choices ha hi
  refine ⟨cap,hcap,?_⟩
  intro θ hθ
  obtain ⟨W,hW,hw⟩ := horizon_steer ha hi hk hK hcap hf hθ
  obtain ⟨L,hL,hl⟩ := horizon_multiplier hi ha hcap hk hW hθ
  have hL' : 1 ≤ L := one_le_two.trans hL
  obtain ⟨F,_,hc⟩ := cut_envelope hi ha hcap hk hW hθ hL'
  obtain ⟨G,_,hg⟩ := compare_gradient hi hκ ha hcap hk hW hθ hL'
  obtain ⟨_,_,C,_,_,hs⟩ := hi.1
  obtain ⟨_,_,_,_,hv⟩ := hi.2
  let R := max W (max L (max (1+C) (max F G)))
  have hr : W ≤ R := le_max_left _ _
  obtain ⟨hr',hr''⟩ := max_le_iff.mp
    (show max L (max (1+C) (max F G)) ≤ R from le_max_right _ _)
  obtain ⟨he,hfg⟩ := max_le_iff.mp hr''
  obtain ⟨hF,hG⟩ := max_le_iff.mp hfg
  refine ⟨k,R,hk,hW.trans_le hr,?_⟩
  intro Ω _ X u hu
  have hs' := (hs Ω X).2.2
  have hv' := (hv Ω X).2.1
  refine ⟨?_,cap_inactive hs' hv' hu hcap hθ.2⟩
  intro T hT
  have ho := hw W le_rfl Ω X u hu T
  have hm := hl Ω X hu hT ho
  refine ⟨envelope_lower hs' hu hT,(envelope_upper hs' hu hT hθ.2).trans
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)),hw R hr Ω X u hu T,
    hm R hr',?_⟩
  intro t ht
  have ht' := zero_lt_one.trans_le hT
  have hh : 0 < X.slope u θ cap T :=
    cutoff_pos hv' hcap.1 ht' (envelope_pos hs' hu hT) u
  exact ⟨(hc Ω X hu hT ho (hm L le_rfl) t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF
      (Real.rpow_nonneg ht'.le _)) (add_nonneg zero_le_one (X.fluct_nonneg t u))),
    (hg Ω X hu hT ho (hm L le_rfl) t ht).trans (mul_le_mul_of_nonneg_right hG hh.le)⟩

theorem flat_ratios (hi : UniformAgeInput.{v} a γ) (ha : 0 < a)
    (hc : 0 < cap) (hall : UniformHorizons.{v} a cap) :
    ∃ ζ A b B : ℝ, 0 < ζ ∧ 1 < A ∧ 0 < b ∧ 0 < B ∧
      AllFractions.{v} fun X => X.FlatRatios cap ζ A b B := by
  obtain ⟨h,c,C,_,_,hs⟩ := hi.1
  obtain ⟨M,_,_,_,hv⟩ := hi.2
  obtain ⟨k,K,hk,hK,hh⟩ := hall (1/8) (by constructor <;> norm_num)
  let L := max 1 (tailMomentConstant k (2*K)*K)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨R,hR,hhalf⟩ := ratio_half.{v} hL ha c C
  obtain ⟨ζ,A,b,B,hζ,hA,hb,hB,hf⟩ := ratio_width.{v}
    (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+4*L) hR hc ha c C M γ
  refine ⟨ζ,A,b,B,hζ,hA,hb,hB,?_⟩
  intro Ω _ X
  obtain ⟨hker,_,hs'⟩ := hs Ω X
  have ht : X.FlatThrough L := (flat_through h hker hs' ha hk (hh Ω X)).mono
    (mul_pos (tailMomentConstant_pos _ _) hK) (le_max_right _ _)
  exact hf hs' (hv Ω X).2.1 (ratio_linear h hker hs' ha hL' ht) (hhalf h hker hs' ht)

theorem stationary_bounds
    (hi : UniformAgeInput.{v} a γ) (ha : 0 < a) (hcap : 0 < cap)
    (hall : UniformHorizons.{v} a cap) (hz : 0 < ζ) (hb : 0 < b) (hL : 0 < L)
    (hf : AllFractions.{v} fun X => X.FlatRatios cap ζ R b L)
    (hflat : UniformFlatInput.{v}) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ {e E : ℝ}, e ≤ d → D ≤ E →
      AllFractions.{v} fun X => X.StationaryBounds cap e E := by
  obtain ⟨h,c,C,_,_,hs⟩ := hi.1
  obtain ⟨M,_,_,_,hv⟩ := hi.2
  obtain ⟨_,_,_,_,hi'⟩ := hflat
  obtain ⟨k,K,hc,hK,hh⟩ := hall (1/8) (by constructor <;> norm_num)
  obtain ⟨d,D,hd,hD,hr⟩ := stationary_range.{v} hc hK hb hL ha hcap hz c C γ M R
  let V := currentFactor k K
  have hV : 0 < V := currentFactor_pos k hK
  refine ⟨d,max D (max (2+K) (max V (V*K))),hd,hD.trans_le (le_max_left _ _),?_⟩
  intro e E he hE Ω _ X
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hE
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₄
  obtain ⟨hk,_,hs'⟩ := hs Ω X
  obtain ⟨_,hv',hg⟩ := hv Ω X
  have hh' := hh Ω X
  have hu : |(0:ℝ)| ≤ a := by simpa only [abs_zero] using ha.le
  refine ⟨hr h hk hs' hv' hh' (hf Ω X) he h₁,?_⟩
  intro ν hl
  have ht' := (hi' Ω X).1.2 ν hl
  have hm {t : ℝ} (ht : 1 ≤ t) := stationary_through h hk hs' hg ha hc hK hh' hl ht' ht
  constructor
  · intro p hp
    have ht := ((hh' 0 hu).1 1 le_rfl).2.1
    rw [Real.sqrt_one,mul_one] at ht
    exact ((hm le_rfl).2.1 p ⟨hp.1,hp.2.le⟩).trans
      ((mul_le_mul_of_nonneg_left ht hV.le).trans h₆)
  intro t ht
  have hB := envelope_pos (θ := 1/8) hs' hu ht
  have hH : 0 < X.slope 0 (1/8) cap t :=
    cutoff_pos hv' hcap (zero_lt_one.trans_le ht) hB 0
  obtain ⟨hs₁,hs₂,hs₃⟩ := hm ht
  exact ⟨fun i => (hs₁ i).trans (mul_le_mul_of_nonneg_right h₃ (by positivity)),
    (hs₂ t ⟨zero_le_one.trans ht,le_rfl⟩).trans (mul_le_mul_of_nonneg_right h₅ hB.le),
    hs₃.trans (mul_le_mul_of_nonneg_right (by linarith only [h₃]) hH.le)⟩

end TetrominoDeposition.Mix.AgesAll
