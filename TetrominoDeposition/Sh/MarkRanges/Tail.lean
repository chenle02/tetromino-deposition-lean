/-
Le Chen. P:sh-chord A3, Chapter 20. A single-site bound for arbitrary marks and physical
times, from K2. Compare Cell/TailOffMean and Cell/ScorePowerTail.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Strip
public import TetrominoDeposition.Sh.Speed.Assembly

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

/-- Convert a two-regime exponential tail with an arbitrary prefactor
and rate to a power tail, allowing a deterministic bias. -/
lemma off_mean {F : Ω → ℝ} {m b s u x : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hc : 0 < c) (hs : 0 ≤ s) (hu : 1 ≤ u)
    (hsu : s ≤ u) (hR : 1 ≤ R) (hR' : u ≤ R^2)
    (hD : 4 ≤ D) (hD' : 2*(C+q) ≤ D*c)
    (hb : 0 ≤ b-m) (hb' : 2*(b-m) ≤ D*R)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ |F ω - m|} ≤
      C * Real.exp (-(c*min (r^2/(1+s)) r))) (hx : 0 < x) :
    P.real {ω | x < |F ω - b|} ≤ (D*R/x)^q := by
  by_cases hz : x ≤ D*R
  · exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans
      (Real.one_le_rpow ((one_le_div hx).mpr hz) hq.le)
  have hsub : {ω | x < |F ω - b|} ⊆ {ω | x/2 ≤ |F ω - m|} := by
    intro ω hω
    change x < |F ω - b| at hω
    change x/2 ≤ |F ω - m|
    have he := abs_sub_le (F ω) m b
    rw [abs_sub_comm m b,abs_of_nonneg hb] at he
    linarith only [he,hω,hb',lt_of_not_ge hz]
  refine ((measureReal_mono hsub).trans (ht _ (by positivity))).trans ?_
  have hr := zero_lt_one.trans_le hR
  have hd : 0 < D := by linarith
  let y := x/(D*R)
  have hy : 1 ≤ y := (one_le_div (by positivity)).mpr (lt_of_not_ge hz).le
  have hyp := zero_lt_one.trans_le hy
  have h₁ : 2*R ≤ x/2 := by
    linarith only [mul_le_mul_of_nonneg_right hD hr.le,lt_of_not_ge hz]
  have h₂ := (tail_minimum hu hR hR' h₁).trans
    (min_le_min (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < 1+s)
      (by linarith only [hsu] : 1+s ≤ 1+u)) le_rfl)
  have hy' : D*y = x/R := by unfold y; field_simp
  have h₃ : (C+q)*y ≤ c*min ((x/2)^2/(1+s)) (x/2) := by
    rw [div_right_comm] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ hc.le,
      mul_le_mul_of_nonneg_right hD' hyp.le,congrArg (fun z => c*z) hy']
  rw [show D*R/x = y⁻¹ by unfold y; rw [inv_div],Real.rpow_def_of_pos (by positivity),
    Real.log_inv]
  conv_lhs => lhs; rw [← Real.exp_log hC]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [Real.log_le_sub_one_of_pos hC,le_mul_of_one_le_right hC.le hy,
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hyp) hq.le,h₃,hq]

/-- Compare at clock time λt. For the power conversion use the larger
duration (1+λ)t so that the lower bound one is uniform in λ. -/
lemma score_tail [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hμ : 0 < chordClock μ) (ha : 0 < a) {δ : ℝ} (hd : 0 < δ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Time, 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a →
      ∀ (z : ℤ) (x : ℝ), 0 < x → P.real {ω | x < |markError P N M 0 t w z ω|} ≤
        (C*longScale δ t/x)^q := by
  obtain ⟨C,c,hC,hr,hcomp⟩ := Speed.comparison μ hμ a ha.le
  let D := max (max 4 (2*(C+q)/c)) (2*C*logFactor δ)
  have hD : 4 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD' : 2*(C+q) ≤ D*c :=
    (div_le_iff₀ hr).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hK : 1 ≤ 1+chordClock μ := by linarith
  have hK' := zero_lt_one.trans_le (long_one hd hK)
  refine ⟨D*longScale δ (1+chordClock μ),mul_pos (by linarith) hK',?_⟩
  intro t ht w hw z x hx
  let s := chordClock μ * (t:ℝ)
  let u : Time := ⟨(1+chordClock μ) * (t:ℝ),by positivity⟩
  have hs : 0 ≤ s := mul_nonneg hμ.le t.2
  have hu : 1 ≤ (u:ℝ) := one_le_mul_of_one_le_of_one_le hK ht
  have hsu : s ≤ (u:ℝ) := mul_le_mul_of_nonneg_right (by linarith) t.2
  have htime : chordTime μ s = t := by
    rw [chordTime,show s / chordClock μ = (t:ℝ) from mul_div_cancel_left₀ _ hμ.ne']
    simp
  have heq : s * chordSpeed μ P N M w = (t:ℝ)*velocity P N M w := by
    unfold s chordSpeed
    field_simp
  have hX : chordScore μ N M s w z = scoreFromZero N M .output w z t := by
    ext ω
    rw [chordScore,htime]
  have hh := hcomp Ω P N M hc s hs w hw.le z
  dsimp only at hh
  rw [hX,heq] at hh
  obtain ⟨_,hlo,hhi,htail⟩ := hh
  have hb : Real.sqrt ((1+s)*Real.log (2+s)) ≤ biasScale u := by
    refine Real.sqrt_le_sqrt (mul_le_mul (by linarith : 1+s ≤ 1+(u:ℝ))
      (Real.log_le_log (by positivity) (by linarith)) (Real.log_nonneg (by linarith)) ?_)
    positivity
  have hm := hb.trans (bias_long hd hu)
  have hl : longScale δ (u:ℝ) = longScale δ (1+chordClock μ)*longScale δ t :=
    Real.mul_rpow (zero_le_one.trans hK) t.2
  simp only [markError,zero_add,mul_assoc D,← hl]
  refine off_mean hq hC hr hs hu hsu (long_one hd hu) (long_time hd hu) hD hD' hlo ?_ htail hx
  have hmax : 2*C*logFactor δ ≤ D := le_max_right _ _
  linarith only [hhi,mul_le_mul_of_nonneg_left hm hC.le,
    mul_le_mul_of_nonneg_right hmax (zero_le_one.trans (long_one hd hu))]

end TetrominoDeposition.Sh.Link.MarkRanges
