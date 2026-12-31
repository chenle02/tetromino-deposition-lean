/-
Le Chen. L:mix-a7, step 4: the first absolute moment of the flat score at
one age, from the meeting of the best paths to two sites. It is at most the mean increment
between the sites plus a small part of the scale of the tails. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Displace.Tails
public import TetrominoDeposition.Cell.FixedMeetLower.Closure
public import TetrominoDeposition.Cell.FixedSecondFluct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Displace

open Graphical Cell Endgame
open Ages (Diagram)
open Ages.SpeedInputProof (score_int score_eq)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- The sticky score is the physical height of the flat start, up to the drift. -/
lemma score_height {ω : S} (hn : good (X.N ω)) (r : ℝ) (y : ℤ) :
    X.score 0 r 0 y ω = X.d * height (X.N ω) (X.B ω) (X.physical r) y 0 - X.drift * r := by
  have h : scoreFromZero X.N (marks ∘ X.B) .output 0 y (X.physical r) ω =
      height (X.N ω) (X.B ω) (X.physical r) y 0 :=
    flat_window hn (marks (X.B ω)) (initialWindow (X.physical r)) y
  rw [score_eq,zero_div,h]

/-- A best route with a distant start is a flat winner with a distant start. -/
lemma far_of_missed {ω : S} (hn : good (X.N ω)) {r R : ℝ} {y : ℤ}
    (h : missed .start y R (X.N ω) (X.B ω) (X.physical r) 0) : ω ∈ farAt X r R y := by
  obtain ⟨⟨cs,x,q⟩,hp,ho,hw⟩ := h
  have ho' : (q:ℝ) = height (X.N ω) (X.B ω) (X.physical r) y 0 := by
    rw [← ho]; exact (zero_add _).symm
  have hq : q ∈ weightsAt (X.N ω) (marks (X.B ω)) 0 (X.physical r) x y := ⟨cs,hp⟩
  have hb := best_weight hn bot_le hq
  obtain ⟨k,hk,cs',hk'⟩ := optimal_weight hn bot_le (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb)
  have h₁ : q ≤ k := by rw [hk] at hb; exact WithBot.coe_le_coe.1 hb
  have h₂ : (k:ℝ) ≤ q := by
    rw [ho']
    have := (profile_max (s := 0) (t := X.physical r) (y := y) (b := marks (X.B ω)) hn 0).2
      ⟨(cs',x,k),hk',rfl⟩
    change (0:ℝ) + (k:ℝ) ≤ _ at this
    rwa [zero_add] at this
  have e : k = q := le_antisymm (by exact_mod_cast h₂) h₁
  refine ⟨x,not_le.1 hw,q,?_,?_⟩
  · have hs : X.slab 0 r = initialWindow (X.physical r) := Speed.slab_zero_eq X r
    rw [hs,← e]
    exact hk
  · rw [score_height hn,← ho',zero_mul,add_zero]

variable (X)

/-- **Step 4.** The fluctuations at one age. -/
theorem fluct_le {r K c C : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : ∀ z : ℝ, 1 ≤ z → X.law.real {ω | z * K < |X.score 0 r 0 0 ω - r * X.speed 0|} ≤
      C * Real.exp (-(c * z))) {m : ℕ} (hm : 1 ≤ m) :
    X.fluct r 0 ≤ ∫ ω, |X.score 0 r 0 m ω - X.score 0 r 0 0 ω| ∂X.law +
      2 * (4 * (5 + √(1536 * C) / c^2) * K) *
        √(X.law.real (farAt X r (((m:ℝ) - 1)/2) 0) + X.law.real (farAt X r (((m:ℝ) - 1)/2) m)) := by
  have hd := X.d_pos
  let s := X.physical r
  let H : ℤ → S → ℝ := fun y ω => height (X.N ω) (X.B ω) s y 0
  let v := velocity X.law X.N (marks ∘ X.B) 0
  have hS (y : ℤ) : ∀ᵐ ω ∂X.law, X.score 0 r 0 y ω = X.d * H y ω - X.drift * r := by
    filter_upwards [good_ae X] with ω hω
    exact score_height hω.1 r y
  have hH (y : ℤ) : (fun ω => (X.score 0 r 0 y ω + X.drift * r) / X.d) =ᵐ[X.law] H y := by
    filter_upwards [hS y] with ω hω
    rw [hω,sub_add_cancel,mul_div_cancel_left₀ _ hd.ne']
  have iH (y : ℤ) : Integrable (H y) X.law :=
    (((score_int X 0 r 0 y).add (integrable_const _)).div_const _).congr (hH y)
  have hg : r * X.speed 0 = X.d * (s * v) - X.drift * r := by
    rw [show (s:ℝ) = r / X.α from physical_coe X hr,Diagram.speed,zero_div,← d_sq]
    simp only [v]
    field_simp
  have hpt : ∀ z : ℝ, 1 ≤ z →
      X.law.real {ω | z * (K / X.d) < |H 0 ω - s * v|} ≤ C * Real.exp (-(c * z)) := fun z hz => by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (ht z hz)
    filter_upwards [hS 0] with ω hω hh
    have hh' : z * (K / X.d) < |H 0 ω - s * v| := hh
    change z * K < |X.score 0 r 0 0 ω - r * X.speed 0|
    rw [hω,hg,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hd]
    calc z * K = X.d * (z * (K / X.d)) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hh' hd
  obtain ⟨iG,hG⟩ := FixedSecond.interval_mass (P := X.law) (Y := H 0) (μ := s * v)
    (div_pos hK hd) hC hc hpt
  have hmeet := fixedMeetLowerSupply.{v} X.α S X.law X.N X.B X.clocks s m hm (iH 0) (iH m) iG
  have hmiss (y : ℤ) : X.law.real {ω | missed .start y (((m:ℝ) - 1)/2) (X.N ω) (X.B ω) s 0} ≤
      X.law.real (farAt X r (((m:ℝ) - 1)/2) y) :=
    mono_good X fun ω hn _ hω => far_of_missed hn hω
  have hsq := Real.sqrt_le_sqrt (add_le_add (hmiss 0) (hmiss m))
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 2)) hsq
    (Real.sqrt_nonneg _) (by positivity)
  have hmain := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 (hmeet.trans hprod)) hd.le
  have e₀ : X.mean r 0 = X.d * ∫ ω, H 0 ω ∂X.law - X.drift * r := by
    rw [Diagram.mean,integral_congr_ae (hS 0),integral_sub ((iH 0).const_mul _)
      (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  have e₁ : X.fluct r 0 = X.d * ∫ ω, |H 0 ω - ∫ ω', H 0 ω' ∂X.law| ∂X.law := by
    rw [Diagram.fluct,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hS 0] with ω hω
    rw [hω,e₀,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hd]
  have e₂ : ∫ ω, |X.score 0 r 0 m ω - X.score 0 r 0 0 ω| ∂X.law =
      X.d * ∫ ω, |H m ω - H 0 ω| ∂X.law := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hS 0,hS m] with ω h₀ h₁
    rw [h₀,h₁,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hd]
  rw [e₁,e₂]
  refine hmain.trans (le_of_eq ?_)
  rw [mul_add,add_comm]
  congr 1
  field_simp

end TetrominoDeposition.Mix.Displace
