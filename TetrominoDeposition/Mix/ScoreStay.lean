/-
Le Chen. Proof of `LowerScoresSupplyEvery`, fifth part: the path that
stays at its site gives log Z_p(θ) ≥ p (θ d + θ²/2) for every θ ≥ 0 and every fraction, hence
the tilt of L:mix-n-f07 with any mean a p, g < a < g + 2. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScoreTilt
public import TetrominoDeposition.Mix.MedianLeaf
public import TetrominoDeposition.Mix.ScoreBias
public import TetrominoDeposition.Cell.Edge.Box

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The best path scores at least what the path that stays collects: every ring at its site. -/
lemma stay_score (p : ℝ) : ∀ᵐ ω ∂X.law,
    X.d * (X.N ω 0 (X.physical p) : ℝ) - X.drift * p ≤ X.score 0 p 0 0 ω := by
  filter_upwards [search_event X.clocks.1] with ω hω
  have h0 : (0 : Time) ≤ X.physical p := bot_le
  obtain ⟨k,hk,le⟩ := stay_count (b := X.B ω) hω.1.1 h0 0
  have z : X.N ω 0 0 = 0 := (hω.1.1 0).1
  have up := best_weight hω.1 h0 hk
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot up)
  have kq : k ≤ q := by rw [← hq] at up; exact WithBot.coe_le_coe.mp up
  have hs : X.HasScore 0 p 0 0 0 ω (X.d * q - X.drift * p) := by
    refine ⟨q,?_,by simp⟩
    rw [ScoreSupply.window]
    exact hq.symm
  refine le_trans ?_ (hs.le_score hω.1 hω.2)
  have : (X.N ω 0 (X.physical p) : ℝ) ≤ q := by
    have : (X.N ω 0 (X.physical p) : ℤ) ≤ q := by omega
    exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_left this X.d_pos.le]

/-- **The lower bound of log Z from the path that stays.** -/
theorem stay_cgf {p θ : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) :
    p * (θ * X.d + θ^2/2) ≤ cgf (X.score 0 p 0 0) X.law θ := by
  have hd := X.d_pos
  have hT : (X.physical p : ℝ) = p / X.d^2 := ScoreSupply.clock X hp
  have hdr : X.drift = X.d * ((1 - X.d^2) / X.d^2) := by
    rw [Diagram.d, Real.sq_sqrt X.pos.le]; rfl
  have law : HasLaw (fun ω => X.N ω 0 (X.physical p)) (poissonMeasure (X.physical p)) X.law := by
    have h := X.clocks.1.2.2.2.2 0 0 (X.physical p) bot_le
    rw [tsub_zero] at h
    refine h.congr ?_
    filter_upwards [search_event X.clocks.1] with ω hω
    rw [(hω.1.1 0).1, Nat.sub_zero]
  let c := X.drift * p
  let F : ℕ → ℝ := fun k => Real.exp (-(θ * c)) * Real.exp (θ * X.d * k)
  have iF : Integrable F (poissonMeasure (X.physical p)) :=
    (Edge.integrable_poisson_exp _ _).const_mul _
  have mF : Measurable F := measurable_of_countable _
  have vF : ∫ ω, F (X.N ω 0 (X.physical p)) ∂X.law =
      Real.exp (-(θ * c) + X.physical p * (Real.exp (θ * X.d) - 1)) := by
    rw [← integral_map law.aemeasurable mF.aestronglyMeasurable, law.map_eq, integral_const_mul,
      Edge.integral_poisson_exp, ← Real.exp_add]
  have iN : Integrable (fun ω => F (X.N ω 0 (X.physical p))) X.law := by
    rw [← law.map_eq] at iF
    exact iF.comp_aemeasurable law.aemeasurable
  have le : Real.exp (p * (θ * X.d + θ^2/2)) ≤ mgf (X.score 0 p 0 0) X.law θ := by
    refine le_trans ?_ (vF.symm.le.trans (integral_mono_ae iN (score_exp X hp θ) ?_))
    · refine Real.exp_le_exp.mpr ?_
      have q := mul_le_mul_of_nonneg_left
        (Real.quadratic_le_exp_of_nonneg (mul_nonneg hθ hd.le)) (X.physical p).2
      have e : (X.physical p : ℝ) * (1 + θ * X.d + (θ * X.d)^2/2) =
          X.physical p + θ * c + p * (θ * X.d + θ^2/2) := by
        simp only [c]
        rw [hT, hdr]
        field_simp
        ring
      change (X.physical p : ℝ) * _ ≤ (X.physical p : ℝ) * _ at q
      rw [e] at q
      linarith
    · filter_upwards [stay_score X p] with ω h
      change Real.exp _ * Real.exp _ ≤ _
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h hθ
      simp only [c]
      linarith
  rw [cgf, ← Real.log_exp (p * _)]
  exact Real.log_le_log (Real.exp_pos _) le

/-- log Z(Θ) ≥ m Θ²/2. -/
theorem stay_square {p θ : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) :
    p * θ^2 / 2 ≤ cgf (X.score 0 p 0 0) X.law θ := by
  have := stay_cgf X hp hθ
  have : 0 ≤ p * (θ * X.d) := mul_nonneg hp (mul_nonneg hθ X.d_pos.le)
  linarith

/-- Z_m(θ) ≥ 1 for θ ≥ 0. -/
lemma tilt_one {m : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) :
    1 ≤ ∫ ω, Real.exp (θ * X.score 0 m 0 0 ω) ∂X.law := by
  have h := (by positivity : (0:ℝ) ≤ m * θ^2 / 2).trans (stay_square X m.cast_nonneg hθ)
  by_contra! no
  have pos : 0 < mgf (X.score 0 m 0 0) X.law θ := mgf_pos (score_exp X m.cast_nonneg θ)
  exact h.not_gt (Real.log_neg pos no)

/-- The largest tilt, 2 (G + 2) with G = 1 + 8 (e + 1) at least the speed. -/
def topTilt : ℝ := 2 * (1 + 8 * (Real.exp 1 + 1) + 2)

/-- **The tilt of L:mix-n-f07**: any mean per unit of time strictly between g and g + 2. -/
theorem score_tilt {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) (hy' : y < 2) :
    ∃ θ ∈ Ioo 0 topTilt, ∫ ω, X.score 0 m 0 0 ω
      ∂(X.law.tilted fun ω => θ * X.score 0 m 0 0 ω) = (X.speed 0 + y) * m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have T0 : 0 < topTilt := by unfold topTilt; positivity
  have mean : ∫ ω, X.score 0 m 0 0 ω ∂X.law ≤ m * X.speed 0 := by
    obtain ⟨_,_,h⟩ := uniformScore.{v} 0 le_rfl
    exact ((h S X).2.1 0 (by simp)).2.2.2.1 m m0.le
  have g := (sticky_speed X).2.2.2
  refine exists_tilt (score_exp X m0.le) T0 (by nlinarith) ?_
  refine lt_of_lt_of_le ?_ (stay_square X m0.le T0.le)
  have k : X.speed 0 + y < topTilt / 2 := by unfold topTilt; linarith
  have := mul_lt_mul_of_pos_right k (mul_pos m0 T0)
  linarith

end TetrominoDeposition.Mix
