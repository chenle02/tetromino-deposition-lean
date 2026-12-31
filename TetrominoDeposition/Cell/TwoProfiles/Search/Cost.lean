/-
Le Chen. The mean cost of the search is of the order of the scale. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.HitEnds
public import TetrominoDeposition.Cell.FixedVarianceUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

universe u

/-- |x| ≤ x²/b + b for b > 0. -/
lemma abs_le_sq_div {b : ℝ} (hb : 0 < b) (x : ℝ) : |x| ≤ x ^ 2 / b + b := by
  rw [div_add' _ _ _ hb.ne', le_div_iff₀ hb]
  nlinarith [sq_nonneg (|x| - b), sq_abs x, abs_nonneg x]

/-- The flat height is within a multiple of the scale of the speed line in
first mean, at every site. -/
lemma flat_mean {α : unitInterval} {v B : ℝ → ℝ} (hl : Tendsto B atTop atTop)
    (hd : DirectionBounds.{u} α v B) :
    ∃ C t₂ : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
      MarkedClocks α P N M → ∀ t : Time, t₂ ≤ (t:ℝ) → ∀ y : ℤ,
        Integrable (fun ω => height (N ω) (M ω) t y 0 - (t:ℝ) * v 0) P ∧
        (∫ ω, |height (N ω) (M ω) t y 0 - (t:ℝ) * v 0| ∂P) ≤ C * B t := by
  obtain ⟨C, t₂, hC, h⟩ := FixedVariance.upper hl hd
  obtain ⟨t₀, A, a, -, -, hv⟩ := hd
  refine ⟨C + 1, t₂, by positivity, ?_⟩
  intro Ω _ P _ N M hm t ht y
  obtain ⟨hb, hi, hle⟩ := h Ω P N M hm t ht y
  rw [(hv Ω P N M hm).1] at hi hle
  have he := FixedVariance.site_eq hm t y
  have h1 : Integrable (fun ω => height (N ω) (M ω) t y 0) P :=
    (FixedVariance.site_integrable hm t y).congr he.symm
  refine ⟨h1.sub (integrable_const _), ?_⟩
  have h2 : (∫ ω, |height (N ω) (M ω) t y 0 - (t:ℝ) * v 0| ∂P) =
      ∫ ω, |FixedVariance.S N M t y ω - (t:ℝ) * v 0| ∂P :=
    integral_congr_ae (he.mono fun ω h => by simp only [h])
  have hR : Integrable (fun ω => (FixedVariance.S N M t y ω - (t:ℝ) * v 0) ^ 2 / B t + B t) P :=
    (hi.div_const _).add (integrable_const _)
  have h3 := integral_mono
    ((FixedVariance.site_integrable hm t y).sub (integrable_const ((t:ℝ) * v 0))).abs hR
    (fun ω => abs_le_sq_div hb (FixedVariance.S N M t y ω - (t:ℝ) * v 0))
  rw [integral_add (hi.div_const _) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul] at h3
  have h4 : (∫ ω, (FixedVariance.S N M t y ω - (t:ℝ) * v 0) ^ 2 ∂P) / B t ≤ C * B t := by
    rw [div_le_iff₀ hb]
    exact hle.trans_eq (by ring)
  rw [h2]
  refine h3.trans ?_
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits}

/-- The cost at a random size 2ᵏ of bounded mean. -/
lemma endCost_mean {t : Time} {m : ℕ} {v a L K : ℝ} (ha : 0 ≤ a)
    (h0 : Integrable (fun ω => height (N ω) (M ω) t 0 0 - (t:ℝ) * v) P)
    (hm : Integrable (fun ω => height (N ω) (M ω) t m 0 - (t:ℝ) * v) P)
    (h0L : (∫ ω, |height (N ω) (M ω) t 0 0 - (t:ℝ) * v| ∂P) ≤ L)
    (hmL : (∫ ω, |height (N ω) (M ω) t m 0 - (t:ℝ) * v| ∂P) ≤ L)
    {f : Ω × (ℕ → ℝ) → ℝ} (hf0 : ∀ p, 0 ≤ f p) (hf : Integrable f (P.prod coins))
    (hfK : (∫ p, f p ∂(P.prod coins)) ≤ K) (A : Set (Ω × (ℕ → ℝ))) :
    Integrable (fun p => endCost N M t m v (a * f p) p.1) (P.prod coins) ∧
      (∫ p in A, endCost N M t m v (a * f p) p.1 ∂(P.prod coins)) ≤ 2 * a * K + 2 * L := by
  let U : ℤ → Ω × (ℕ → ℝ) → ℝ := fun y p => |height (N p.1) (M p.1) t y 0 - (t:ℝ) * v|
  have i0 : Integrable (U 0) (P.prod coins) := h0.abs.comp_fst coins
  have im : Integrable (U m) (P.prod coins) := hm.abs.comp_fst coins
  have pos : ∀ {g : Ω → ℝ}, Integrable g P →
      Integrable (fun p : Ω × (ℕ → ℝ) => max 0 (g p.1)) (P.prod coins) := fun {g} hg => by
    have := hg.pos_part.comp_fst (coins)
    simpa only [max_comm] using this
  have hi : Integrable (fun p => endCost N M t m v (a * f p) p.1) (P.prod coins) :=
    (((hf.const_mul a).const_mul 2).add (pos h0)).add (pos hm)
  refine ⟨hi, ?_⟩
  have hnn : ∀ p, 0 ≤ endCost N M t m v (a * f p) p.1 := fun p => by
    have := mul_nonneg ha (hf0 p)
    unfold endCost; positivity
  have hR : Integrable (fun p => 2 * a * f p + U 0 p + U m p) (P.prod coins) :=
    ((hf.const_mul (2 * a)).add i0).add im
  have hle : ∀ p, endCost N M t m v (a * f p) p.1 ≤ 2 * a * f p + U 0 p + U m p := fun p => by
    have e0 : max 0 (height (N p.1) (M p.1) t 0 0 - (t:ℝ) * v) ≤ U 0 p :=
      max_le (abs_nonneg _) (le_abs_self _)
    have em : max 0 (height (N p.1) (M p.1) t m 0 - (t:ℝ) * v) ≤ U m p :=
      max_le (abs_nonneg _) (le_abs_self _)
    unfold endCost
    linarith
  have e0 : (∫ p, U 0 p ∂(P.prod coins)) ≤ L := by
    have := integral_fun_fst (μ := P) (ν := coins)
      (fun ω => |height (N ω) (M ω) t 0 0 - (t:ℝ) * v|)
    rw [probReal_univ, one_smul] at this
    exact this.trans_le h0L
  have em : (∫ p, U m p ∂(P.prod coins)) ≤ L := by
    have := integral_fun_fst (μ := P) (ν := coins)
      (fun ω => |height (N ω) (M ω) t m 0 - (t:ℝ) * v|)
    rw [probReal_univ, one_smul] at this
    exact this.trans_le hmL
  have i1 : Integrable (fun p => 2 * a * f p) (P.prod coins) := hf.const_mul _
  have i2 : Integrable (fun p => 2 * a * f p + U 0 p) (P.prod coins) := i1.add i0
  have h1 := integral_mono hi hR hle
  rw [integral_add i2 im, integral_add i1 i0, integral_const_mul] at h1
  have h2 : 2 * a * (∫ p, f p ∂(P.prod coins)) ≤ 2 * a * K :=
    mul_le_mul_of_nonneg_left hfK (by positivity)
  refine (setIntegral_le_integral hi (Eventually.of_forall hnn)).trans ?_
  linarith

end TetrominoDeposition.Cell.TwoProfiles
