/-
Le Chen. L:mix-a7, step 3: the mean loss of the flat score. A stationary
profile with the mean gain r g is compared with the flat start: its winning path pays the
profile at slope ε/(2A), and the larger tilted score pays the rest. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Displace.Tails
public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Cell.FixedSecondAnnuli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Displace

open Graphical Cell
open Ages (Diagram)
open Ages.SpeedInputProof (score_int)
open Cell.FixedSecond (penalized penalized_mean)

universe v

/-- The largest increments bound the moments of the single increments. -/
lemma moments_of_osc {ν : Measure (Profile ℝ)} {O : ℕ → ℝ}
    (h : ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
      Integrable (fun P => Gaussian.oscillation m y P ^ q) ν ∧
      ∫ P, Gaussian.oscillation m y P ^ q ∂ν ≤ O q * (m:ℝ) ^ ((q:ℝ) / 2)) :
    SpatialMoments ν id O := by
  intro p hp y m hm
  obtain ⟨hi,hl⟩ := h p m y (by omega) hm
  have hme : Measurable (fun P : Profile ℝ => id P (y+m) - id P y) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hle (P : Profile ℝ) : |id P (y+m) - id P y| ^ (p:ℝ) ≤ Gaussian.oscillation m y P ^ p := by
    rw [Real.rpow_natCast]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
    have hmem : (m:ℤ) ∈ Gaussian.radius m := by
      simp only [Gaussian.radius,Finset.mem_Icc]; omega
    exact Finset.le_sup' (fun i => |P (y + i) - P y|) hmem
  have hi' : Integrable (fun P : Profile ℝ => |id P (y+m) - id P y| ^ (p:ℝ)) ν :=
    hi.mono' ((continuous_abs.measurable.comp hme).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun P => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle P)
  refine ⟨hme.aemeasurable,hi',(integral_mono hi' hi hle).trans (hl.trans_eq ?_)⟩
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 2
  ring

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- The winning path from a profile, split between the profile and the two scores. -/
lemma split {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (r : ℝ) (P : Profile ℝ)
    {A ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hP : BddAbove (range fun x : ℤ => P x - ε * |(x:ℝ)| / (2*A))) :
    X.evolve r P ω 0 ≤ penalized A ε P + (1 - ε) * X.score 0 r 0 0 ω +
      ε * top X (1/A) 0 r 0 ω := by
  obtain ⟨x,q,hx,he⟩ := (Diagram.evolve_output Speed.lineInput.{v} hn hd r P 0).2
  have h₁ := hx.le_score hn hd
  have h₂ := le_top hn hd (l := 1/A) hx
  have h₃ : P x - ε * |(x:ℝ)| / (2*A) ≤ penalized A ε P := le_ciSup hP x
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hε1)
  have h₅ := mul_le_mul_of_nonneg_left h₂ hε0
  rw [Int.cast_zero,sub_zero] at h₅
  have e : ε * (q + 1/A/2 * |(x:ℝ)|) = ε * q + ε * |(x:ℝ)| / (2*A) := by
    rw [div_div,mul_comm A 2]; ring
  rw [e] at h₅
  rw [he]
  linarith only [h₃,h₄,h₅]

variable (X)

/-- The mean is at most r g. -/
lemma mean_le {r : ℝ} (hr : 0 ≤ r) : X.mean r 0 ≤ r * X.speed 0 := by
  obtain ⟨_,_,h⟩ := uniformScore.{v} 0 le_rfl
  exact ((h S X).2.1 0 (by simp)).2.2.2.1 r hr

/-- **Step 3.** The mean loss at one age. -/
theorem mean_gap {ν : Measure (Profile ℝ)} (hν : X.FlatLimit ν) (hi : X.Invariant ν)
    {r A ε b : ℝ} (hr : 0 ≤ r) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2)
    (hbdd : ∀ᵐ P ∂ν, BddAbove (range fun x : ℤ => P x - ε * |(x:ℝ)| / (2*A)))
    (hΦ : Integrable (penalized A ε) ν)
    (ht : ∫ ω, top X (1/A) 0 r 0 ω ∂X.law ≤ r * X.speed 0 + b) :
    r * X.speed 0 - X.mean r 0 ≤ 2 * (∫ P, penalized A ε P ∂ν + ε * b) := by
  have := hν.1
  obtain ⟨hc,hc'⟩ := (hi.2 r hr).2 0
  let F := fun ω => (1 - ε) * X.score 0 r 0 0 ω + ε * top X (1/A) 0 r 0 ω
  have iF : Integrable F X.law :=
    ((score_int X 0 r 0 0).const_mul _).add ((top_int X (1/A) 0 r 0).const_mul _)
  have i₁ : Integrable (fun z : Profile ℝ × S => penalized A ε z.1) (ν.prod X.law) :=
    hΦ.comp_fst X.law
  have i₂ : Integrable (fun z : Profile ℝ × S => F z.2) (ν.prod X.law) := iF.comp_snd ν
  have hae : ∀ᵐ z ∂ν.prod X.law, X.current r 0 z ≤
      penalized A ε z.1 + F z.2 - r * X.speed 0 := by
    have h₁ : ∀ᵐ z ∂ν.prod X.law, good (X.N z.2) ∧ exactDepth (X.N z.2) :=
      Measure.quasiMeasurePreserving_snd.ae (good_ae X)
    have h₂ : ∀ᵐ z ∂ν.prod X.law, z.1 0 = 0 ∧
        BddAbove (range fun x : ℤ => z.1 x - ε * |(x:ℝ)| / (2*A)) :=
      Measure.quasiMeasurePreserving_fst.ae (hν.2.1.and hbdd)
    filter_upwards [h₁,h₂] with z hz hz'
    have := split hz.1 hz.2 r z.1 hε0 (by linarith only [hε]) hz'.2
    simp only [Diagram.current,F,hz'.1,sub_zero]
    linarith only [this]
  have h := integral_mono_ae hc ((i₁.add i₂).sub (integrable_const _)) hae
  have e₁ : ∫ z : Profile ℝ × S, penalized A ε z.1 ∂ν.prod X.law = ∫ P, penalized A ε P ∂ν := by
    rw [integral_fun_fst]; simp
  have e₂ : ∫ z : Profile ℝ × S, F z.2 ∂ν.prod X.law = ∫ ω, F ω ∂X.law := by
    rw [integral_fun_snd]; simp
  have e₃ : ∫ ω, F ω ∂X.law = (1 - ε) * X.mean r 0 + ε * ∫ ω, top X (1/A) 0 r 0 ω ∂X.law := by
    simp only [F]
    rw [integral_add ((score_int X 0 r 0 0).const_mul _) ((top_int X (1/A) 0 r 0).const_mul _),
      integral_const_mul,integral_const_mul]
    rfl
  have e₄ : ∫ z : Profile ℝ × S, (penalized A ε z.1 + F z.2 - r * X.speed 0) ∂ν.prod X.law =
      ∫ P, penalized A ε P ∂ν + ∫ ω, F ω ∂X.law - r * X.speed 0 := by
    have i₃ : Integrable (fun z : Profile ℝ × S => penalized A ε z.1 + F z.2) (ν.prod X.law) :=
      i₁.add i₂
    rw [integral_sub i₃ (integrable_const _),integral_add i₁ i₂,e₁,e₂]
    simp
  rw [hc'] at h
  replace h := h.trans_eq e₄
  rw [e₃] at h
  exact (FixedSecond.gap (sv := r * X.speed 0) (ES := X.mean r 0)
    (EΦ := ∫ P, penalized A ε P ∂ν) (EG := ∫ ω, top X (1/A) 0 r 0 ω ∂X.law)
    (by linarith only [h]) (mean_le X hr) le_rfl ht hε0 hε).2

end TetrominoDeposition.Mix.Displace
