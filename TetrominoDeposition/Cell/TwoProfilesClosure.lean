/-
Le Chen. The two profiles: proof of the producer of `TwoProfileBounds`. Book, Chapter 15
(L:fixed-two-profiles) and Chapter 15 (E:fixed-rough, clause (i)).
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Supply
public import TetrominoDeposition.Cell.TwoProfiles.SecondMoment
public import TetrominoDeposition.Cell.DirectionClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables TwoProfiles

universe u

namespace TwoProfiles

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure σ] in
/-- Clause (i): the evolved gradients keep the stationary law. -/
lemma rough_evolved {t : Time} (hlaw : HasLaw (fun p : Ω × Profile ℝ =>
      Ages.repin (fun i => height (N p.1) (M p.1) t i p.2)) σ (P.prod σ))
    {c : ℝ} {m : ℕ} (hi : Integrable (fun X : Profile ℝ => X m) σ)
    (hc : c * Real.sqrt m ≤ ∫ X, |X m| ∂σ) :
    Integrable (fun p : Ω × Profile ℝ =>
      height (N p.1) (M p.1) t m p.2 - height (N p.1) (M p.1) t 0 p.2) (P.prod σ) ∧
    c * Real.sqrt m ≤ ∫ p, |height (N p.1) (M p.1) t m p.2 -
      height (N p.1) (M p.1) t 0 p.2| ∂(P.prod σ) := by
  have h1 := hlaw.integrable_comp hi
  have h2 := hlaw.integral_comp hi.abs.aestronglyMeasurable
  exact ⟨h1, hc.trans_eq h2.symm⟩

/-- The gradient estimate on the clocks with coins holds on the clocks. -/
lemma remove_coins (hm : MarkedClocks α P N M) (t : Time) (i : ℤ) {b : ℝ}
    (h : Integrable (fun p : (Ω × (ℕ → ℝ)) × Profile ℝ =>
        incr t i ((N p.1.1, M p.1.1), p.2)) ((P.prod coins).prod σ) ∧
      (∫ p : (Ω × (ℕ → ℝ)) × Profile ℝ, |incr t i ((N p.1.1, M p.1.1), p.2)|
        ∂((P.prod coins).prod σ)) ≤ b) :
    Integrable (fun p : Ω × Profile ℝ => incr t i ((N p.1, M p.1), p.2)) (P.prod σ) ∧
      (∫ p : Ω × Profile ℝ, |incr t i ((N p.1, M p.1), p.2)| ∂(P.prod σ)) ≤ b := by
  have hq : MeasurePreserving (Prod.fst : Ω × (ℕ → ℝ) → Ω) (P.prod coins) P :=
    measurePreserving_fst
  have hf : Measurable (fun p : Ω × Profile ℝ => incr t i ((N p.1, M p.1), p.2)) :=
    (incr_meas t i).comp (((hm.1.1.comp measurable_fst).prodMk
      (hm.2.1.comp measurable_fst)).prodMk measurable_snd)
  exact ⟨(prod_transfer hq σ hf).1.mp h.1,
    (prod_transfer hq σ (continuous_abs.measurable.comp hf)).2.symm.trans_le h.2⟩

end TwoProfiles

/-- L:fixed-two-profiles, with E:fixed-rough for the first clause: the statement. -/
theorem twoProfiles : TwoProfilesSupply.{u} := by
  intro α ha S v σ hI hl hpath hd hσ
  have hσ' := hσ
  obtain ⟨hprob, hpin, -, hmean, ⟨c, C₀, hc, -, hrough⟩, ⟨K, hK⟩, hinv⟩ := hσ'
  have hdir := conditionalDirections.{u} α ha S v hI hl hpath hd
  obtain ⟨c₁, C, t₀, hc₁, hC, ht₀, hends⟩ := bothEnds_supply.{u} hI hl hdir hd 7
  obtain ⟨L, t₂, hL, hflat⟩ := flat_mean.{u} hl hd
  obtain ⟨A, hA, hsecond⟩ := second_moment.{u} hK hpin
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hl.eventually_gt_atTop 0)
  set s := max T 1 with hs
  have hs0 : 0 < s := one_pos.trans_le (le_max_right _ _)
  have hBs : 0 < S.B s := hT s (le_max_left _ _)
  set W := S.B s ^ 2 / s with hW
  have hW0 : 0 < W := by positivity
  set K₀ := A * (1 + W ^ 2) with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨σ, hprob, c, (2 * L + 4 * C) / c₁ + 2 * (K₀ + 1) * (W + 1), max t₀ (max t₂ s), hc,
    by positivity, ?_⟩
  intro Ω _ P _ N M hm t ht G H
  have hta : t₀ ≤ (t:ℝ) := (le_max_left _ _).trans ht
  have htb : t₂ ≤ (t:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hts : s ≤ (t:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht1 : (1:ℝ) ≤ t := ht₀.trans hta
  have htp : (0:ℝ) < t := one_pos.trans_le ht1
  refine ⟨fun m hm1 => rough_evolved (hinv Ω P N M hm t).1 (hmean m).1 (hrough m hm1).2.1, ?_⟩
  obtain ⟨hB, m, R, hm1, hmlo, hmhi, hbe⟩ := hends Ω P N M hm t hta
  have hmc := extend_clocks hm
  -- growth of the scale
  have hconv : ConvexOn ℝ univ v := by
    obtain ⟨_, _, _, _, _, hv⟩ := hd
    rw [← (hv Ω P N M hm).1]
    exact cell_convex hm
  have hBW : S.B t ^ 2 ≤ W * t := by
    have := width_ratio_anti hconv hI hs0 hts hBs hB
    rwa [div_le_iff₀ htp] at this
  have hBt : S.B t ≤ (W + 1) * t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht1 (mul_nonneg hW0.le htp.le), sq_nonneg (W * t),
      mul_pos hW0 htp, mul_pos htp htp]
  -- the inputs of the comparison
  have hF : ∀ k : ℤ, (t:ℝ) * v 0 - L * S.B t ≤
      ∫ ω : Ω × (ℕ → ℝ), height ((N ∘ Prod.fst) ω) ((M ∘ Prod.fst) ω) t k 0 ∂(P.prod coins) := by
    intro k
    obtain ⟨h1, h2⟩ := hflat _ (P.prod coins) (N ∘ Prod.fst) (M ∘ Prod.fst) hmc t htb k
    have h3 := neg_abs_le (∫ ω : Ω × (ℕ → ℝ),
      (height ((N ∘ Prod.fst) ω) ((M ∘ Prod.fst) ω) t k 0 - (t:ℝ) * v 0) ∂(P.prod coins))
    have h4 := abs_integral_le_integral_abs (μ := P.prod coins) (f := fun ω : Ω × (ℕ → ℝ) =>
      height ((N ∘ Prod.fst) ω) ((M ∘ Prod.fst) ω) t k 0 - (t:ℝ) * v 0)
    have h5 : Integrable (fun ω : Ω × (ℕ → ℝ) =>
        height ((N ∘ Prod.fst) ω) ((M ∘ Prod.fst) ω) t k 0) (P.prod coins) :=
      (h1.add (integrable_const ((t:ℝ) * v 0))).congr
        (Eventually.of_forall fun ω => sub_add_cancel _ _)
    rw [integral_sub h5 (integrable_const _), integral_const, probReal_univ, one_smul] at h3 h4
    linarith
  have hK2 : ∀ k : ℕ, k ≤ m →
      Integrable (fun p : (Ω × (ℕ → ℝ)) × Profile ℝ =>
        (height ((N ∘ Prod.fst) p.1) ((M ∘ Prod.fst) p.1) t k p.2 -
          height ((N ∘ Prod.fst) p.1) ((M ∘ Prod.fst) p.1) t k 0) ^ 2) ((P.prod coins).prod σ) ∧
      (∫ p : (Ω × (ℕ → ℝ)) × Profile ℝ,
        (height ((N ∘ Prod.fst) p.1) ((M ∘ Prod.fst) p.1) t k p.2 -
          height ((N ∘ Prod.fst) p.1) ((M ∘ Prod.fst) p.1) t k 0) ^ 2
        ∂((P.prod coins).prod σ)) ≤ K₀ * (t:ℝ) ^ 5 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hsecond hmc t ht1 (k:ℤ)
    refine ⟨h1, h2.trans ?_⟩
    have hk1 : (k:ℝ) ≤ W * t := (show (k:ℝ) ≤ m by exact_mod_cast hk).trans (hmhi.trans hBW)
    have hk2 : (((k:ℤ):ℝ)) ^ 2 ≤ W ^ 2 * (t:ℝ) ^ 5 := by
      push_cast
      calc (k:ℝ) ^ 2 ≤ (W * t) ^ 2 := by gcongr
        _ = W ^ 2 * (t:ℝ) ^ 2 := by ring
        _ ≤ W ^ 2 * (t:ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by norm_num)) (sq_nonneg W)
    rw [hK₀]
    calc A * ((t:ℝ) ^ 5 + ((k:ℤ):ℝ) ^ 2) ≤ A * ((t:ℝ) ^ 5 + W ^ 2 * (t:ℝ) ^ 5) := by gcongr
      _ = _ := by ring
  have hl0 : 0 < 1 / (t:ℝ) ^ 6 := by positivity
  have hcomp := comparison hmc hσ t hm1 hl0 hbe hF hK2
  -- the arithmetic of the bound
  have hbound : (2 * (L * S.B t) + 4 * (C * S.B t) + (2 * m + 2) *
      ((1 / (t:ℝ) ^ 6 * (K₀ * (t:ℝ) ^ 5) + 1 / (t:ℝ) ^ 7 / (1 / (t:ℝ) ^ 6)) / 2)) / m ≤
      ((2 * L + 4 * C) / c₁ + 2 * (K₀ + 1) * (W + 1)) / S.B t := by
    have hmp : (0:ℝ) < m := by exact_mod_cast hm1
    have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
    have e1 : (1 / (t:ℝ) ^ 6 * (K₀ * (t:ℝ) ^ 5) + 1 / (t:ℝ) ^ 7 / (1 / (t:ℝ) ^ 6)) / 2 =
        (K₀ + 1) / (2 * t) := by field_simp
    rw [e1, add_div (2 * (L * S.B t) + 4 * (C * S.B t)) _ (m:ℝ),
      add_div ((2 * L + 4 * C) / c₁) _ (S.B t)]
    have b1 : (2 * (L * S.B t) + 4 * (C * S.B t)) / m ≤ (2 * L + 4 * C) / c₁ / S.B t := by
      rw [div_div, div_le_div_iff₀ hmp (by positivity)]
      have := mul_le_mul_of_nonneg_left hmlo (show 0 ≤ 2 * L + 4 * C by positivity)
      nlinarith
    have b2 : (2 * (m:ℝ) + 2) * ((K₀ + 1) / (2 * t)) / m ≤ 2 * (K₀ + 1) / t := by
      rw [div_le_div_iff₀ hmp htp]
      have : (2 * (m:ℝ) + 2) * ((K₀ + 1) / (2 * t)) * t = (m + 1) * (K₀ + 1) := by field_simp
      rw [this]
      nlinarith
    have b3 : 2 * (K₀ + 1) / t ≤ 2 * (K₀ + 1) * (W + 1) / S.B t := by
      rw [div_le_div_iff₀ htp hB]
      calc 2 * (K₀ + 1) * S.B t ≤ 2 * (K₀ + 1) * ((W + 1) * t) := by gcongr
        _ = _ := by ring
    linarith
  intro i
  exact remove_coins hm t i ⟨(hcomp i).1, (hcomp i).2.trans hbound⟩

end TetrominoDeposition.Cell
