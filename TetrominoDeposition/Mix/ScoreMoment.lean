/-
Le Chen. Proof of `LowerScoresSupplyEvery`, third part: the exponential
moments of the score at any rate, and the tail (E:mix-n-f07-3) of L:mix-n-f07: the part of the
tilted mean where some path reaches or scores more than H p is at most exp(-p). All constants
serve every fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ReachRate
public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Ages.SlabScore
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Speed.GradientSubadd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

universe v

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A tail at the rate 2 L gives the exponential moment at the rate L. -/
lemma tail_moment {G : Ω → ℝ} (hG : AEStronglyMeasurable G μ) {L K : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (tail : ∀ k : ℕ, μ.real {ω | (k:ℝ) < |G ω|} ≤ 3 * Real.exp (K - 2 * L * k)) :
    Integrable (fun ω => Real.exp (L * |G ω|)) μ ∧
      ∫ ω, Real.exp (L * |G ω|) ∂μ ≤ 7 * Real.exp (K + L) := by
  have L0 : 0 < L := by linarith
  let q := Real.exp (-L)
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q ≤ 1/2 := by
    have h : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have e : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
    exact h.trans e
  have mE (k : ℕ) : NullMeasurableSet {ω | (k:ℝ) < |G ω|} μ :=
    nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable hG.aemeasurable)
  have point (ω : Ω) : ENNReal.ofReal (Real.exp (L * |G ω|)) ≤ 1 +
      ∑' k : ℕ, ({ω | (k:ℝ) < |G ω|}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (L * (k+1)))) ω) := by
    rcases (abs_nonneg (G ω)).eq_or_lt with h | h
    · rw [← h]; simp
    · obtain ⟨k,hk,hk'⟩ : ∃ k : ℕ, (k:ℝ) < |G ω| ∧ |G ω| ≤ k + 1 := by
        refine ⟨⌈|G ω|⌉₊ - 1,?_,?_⟩
        · have p := Nat.ceil_pos.mpr h
          have := Nat.ceil_lt_add_one h.le
          rw [Nat.cast_sub p]; push_cast; linarith
        · have p := Nat.ceil_pos.mpr h
          have := Nat.le_ceil |G ω|
          rw [Nat.cast_sub p]; push_cast; linarith
      refine le_trans ?_ (le_add_left (le_tsum _ k))
      rw [indicator_of_mem (show ω ∈ {ω | (k:ℝ) < |G ω|} from hk)]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk' L0.le))
  have term (k : ℕ) : ENNReal.ofReal (Real.exp (L * (k+1))) * μ {ω | (k:ℝ) < |G ω|} ≤
      ENNReal.ofReal (3 * Real.exp (K + L) * q^k) := by
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (tail k) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add, mul_assoc (3:ℝ), ← Real.exp_add]
    congr 2
    ring
  have geo : HasSum (fun k : ℕ => 3 * Real.exp (K + L) * q^k)
      (3 * Real.exp (K + L) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one q0.le (by linarith)).mul_left _
  have big : 1 ≤ Real.exp (K + L) := Real.one_le_exp (by linarith)
  have inv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have total : ∫⁻ ω, ENNReal.ofReal (Real.exp (L * |G ω|)) ∂μ ≤
      ENNReal.ofReal (7 * Real.exp (K + L)) := by
    calc _ ≤ ∫⁻ ω, (1 + ∑' k : ℕ, ({ω | (k:ℝ) < |G ω|}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (L * (k+1)))) ω)) ∂μ := lintegral_mono point
      _ = 1 + ∑' k : ℕ, ENNReal.ofReal (Real.exp (L * (k+1))) * μ {ω | (k:ℝ) < |G ω|} := by
          rw [lintegral_add_left measurable_const, lintegral_tsum fun k =>
            aemeasurable_const.indicator₀ (mE k)]
          simp only [lintegral_const, measure_univ, mul_one]
          congr 1
          exact tsum_congr fun k => lintegral_indicator_const₀ (mE k) _
      _ ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (3 * Real.exp (K + L) * q^k) :=
          add_le_add_right (tsum_le_tsum fun k => term k) _
      _ = ENNReal.ofReal (1 + 3 * Real.exp (K + L) * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) geo.summable, geo.tsum_eq,
            ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity)
              (inv_nonneg.mpr (by linarith))), ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left inv (by positivity : 0 ≤ 3 * Real.exp (K + L))
          linarith)
  have mF : AEStronglyMeasurable (fun ω => Real.exp (L * |G ω|)) μ :=
    (Real.measurable_exp.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable
        hG.aemeasurable).const_mul L)).aestronglyMeasurable
  have pos : 0 ≤ᵐ[μ] fun ω => Real.exp (L * |G ω|) := .of_forall fun _ => (Real.exp_pos _).le
  refine ⟨⟨mF,(hasFiniteIntegral_iff_ofReal pos).mpr (total.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae pos mF]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) total

/-- On an event of chance π the integral of f is at most (s E f² + π / s) / 2. -/
lemma small_part {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (f0 : ∀ ω, 0 ≤ f ω) {g : Ω → ℝ}
    (hg : Integrable g μ) (le : ∀ ω, f ω ^ 2 ≤ g ω) {E : Set Ω} {s : ℝ}
    (hs : 0 < s) : ∫ ω in E, f ω ∂μ ≤ (s * ∫ ω, g ω ∂μ + μ.real E / s) / 2 := by
  have g0 (ω : Ω) : 0 ≤ g ω := (sq_nonneg _).trans (le ω)
  have pt (ω : Ω) : f ω ≤ (s * g ω + 1/s) / 2 := by
    have h : 0 ≤ (s * f ω - 1)^2 / s := by positivity
    have e : (s * f ω - 1)^2 / s = s * f ω ^ 2 - 2 * f ω + 1/s := by field_simp; ring
    have := mul_le_mul_of_nonneg_left (le ω) hs.le
    linarith
  have i : Integrable (fun ω => (s * g ω + 1/s) / 2) μ :=
    ((hg.const_mul s).add (integrable_const _)).div_const 2
  have fi : Integrable f μ := i.mono' hf (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (f0 ω)]; exact pt ω)
  refine (setIntegral_mono fi.integrableOn i.integrableOn pt).trans ?_
  rw [integral_div, integral_add (hg.const_mul s).integrableOn (integrable_const _),
    integral_const_mul]
  have a := mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := E) hg (.of_forall g0)) hs.le
  have b : ∫ _ in E, 1/s ∂μ = μ.real E / s := by simp [div_eq_mul_inv]
  rw [b]
  linarith

end Tail

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- Some path of duration p ends further than z or has a score above z in size. -/
def farPath (p z : ℝ) : Set S :=
  {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧ (z < |(x : ℝ)| ∨ z < |q|)}

/-- The best score is the score of a path. -/
lemma score_far (p z : ℝ) : ∀ᵐ ω ∂X.law, z < |X.score 0 p 0 0 ω| → ω ∈ farPath X p z := by
  filter_upwards [search_event X.clocks.1] with ω hω h
  obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 0 p 0 0
  exact ⟨x,_,hx,Or.inr h⟩

/-- The exponential moment of the score at any rate L ≥ 1. -/
theorem score_moments {p L : ℝ} (hp : 0 ≤ p) (hL : 1 ≤ L) :
    Integrable (fun ω => Real.exp (L * |X.score 0 p 0 0 ω|)) X.law ∧
      ∫ ω, Real.exp (L * |X.score 0 p 0 0 ω|) ∂X.law ≤
        7 * Real.exp (pathRate (2*L) * p + L) := by
  have K0 : 0 ≤ pathRate (2*L) * p := mul_nonneg (by unfold pathRate; positivity) hp
  refine tail_moment (X.score_integrable Speed.lineInput.{v} 0 p 0 0).aestronglyMeasurable hL K0
    fun k => ?_
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (reach_rate X (z := k) hp (by linarith : 0 ≤ 2*L))
  filter_upwards [score_far X p k] with ω h using h

/-- The numbers of the tail: H = `tailWidth Θ` serves all tilts up to Θ. -/
def tailWidth (Θ : ℝ) : ℝ := pathRate (4 * (1 + Θ)) + pathRate 2 + 2 * Θ + 10

/-- **(E:mix-n-f07-3).** The part of the tilted mean on an event where some path reaches or scores
more than H p is at most exp(-p). -/
theorem far_part {Θ θ p : ℝ} (hθ : 0 ≤ θ) (hΘ : θ ≤ Θ) (hp : 1 ≤ p) {E : Set S}
    (hE : X.law.real E ≤ 3 * Real.exp
      (pathRate 2 * p - 2 * (tailWidth Θ * p))) :
    ∫ ω in E, (1 + |X.score 0 p 0 0 ω|) * Real.exp (θ * X.score 0 p 0 0 ω) ∂X.law ≤
      Real.exp (-p) := by
  let G := X.score 0 p 0 0
  have p0 : 0 ≤ p := by linarith
  have T0 : 0 ≤ Θ := hθ.trans hΘ
  obtain ⟨gi,gb⟩ := score_moments X p0 (by linarith : 1 ≤ 2 * (1 + Θ))
  have mG := (X.score_integrable Speed.lineInput.{v} 0 p 0 0).aestronglyMeasurable
  have mf : AEStronglyMeasurable (fun ω => (1 + |G ω|) * Real.exp (θ * G ω)) X.law :=
    ((aemeasurable_const.add (continuous_abs.measurable.comp_aemeasurable mG.aemeasurable)).mul
      (Real.measurable_exp.comp_aemeasurable (mG.aemeasurable.const_mul θ))).aestronglyMeasurable
  have sq (ω : S) : ((1 + |G ω|) * Real.exp (θ * G ω))^2 ≤ Real.exp (2 * (1 + Θ) * |G ω|) := by
    have a : 1 + |G ω| ≤ Real.exp |G ω| := by linarith [Real.add_one_le_exp |G ω|]
    have b : Real.exp (θ * G ω) ≤ Real.exp (Θ * |G ω|) := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hθ).trans
        (mul_le_mul_of_nonneg_right hΘ (abs_nonneg _)))
    have c := mul_le_mul a b (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at c
    refine (pow_le_pow_left₀ (by positivity) c 2).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  let A := pathRate (4 * (1 + Θ)) * p + 2 * (1 + Θ) + p + 4
  have h := small_part mf (fun ω => by positivity) gi sq (E := E) (Real.exp_pos (-A))
  refine h.trans ?_
  have e : 2 * (2 * (1 + Θ)) = 4 * (1 + Θ) := by ring
  rw [e] at gb
  have eight : (8:ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (1:ℝ)
    have k : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [k]
    calc (8:ℝ) ≤ 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have one : Real.exp (-A) * ∫ ω, Real.exp (2 * (1 + Θ) * |G ω|) ∂X.law ≤ Real.exp (-p) := by
    refine (mul_le_mul_of_nonneg_left gb (Real.exp_pos _).le).trans ?_
    have k : Real.exp (-A) * (7 * Real.exp (pathRate (4 * (1 + Θ)) * p + 2 * (1 + Θ))) =
        7 * Real.exp (-4) * Real.exp (-p) := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; simp only [A]; ring
    rw [k]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have two : X.law.real E / Real.exp (-A) ≤ Real.exp (-p) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    refine (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have R0 : 0 ≤ pathRate (4 * (1 + Θ)) := by unfold pathRate; positivity
    have R2 : 0 ≤ pathRate 2 := by unfold pathRate; positivity
    have k : pathRate 2 * p - 2 * (tailWidth Θ * p) + A ≤ -4 + -p := by
      simp only [A, tailWidth]
      nlinarith [mul_nonneg R0 p0, mul_nonneg R2 p0, mul_le_mul_of_nonneg_left hp T0]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr k) (by norm_num)).trans ?_
    rw [Real.exp_add, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  linarith

end TetrominoDeposition.Mix
