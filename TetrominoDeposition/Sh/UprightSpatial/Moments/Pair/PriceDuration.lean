/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/PriceDuration.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.PriceRead
public import TetrominoDeposition.Cell.PairedContactsEndClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Normalize before using the mixed power inequality. One extra unit
covers durations below one. The full sum of contact times is used here. -/
lemma duration_power (ins : Inputs.{u}) (hc : Clocks P N) (t : Time) (n p : ℕ)
    {h : ℝ} (hh : 1 ≤ h) :
    duration P N t n p h ≤ ENNReal.ofReal ((1+h)^p) *
      (ENNReal.ofReal (scale P N t n p) * (1 + (1 +
        ∫⁻ w, Contacts.time (N w) t [(0,0)] [(n,0)] h ^ (p+2) ∂P))) := by
  obtain ⟨Z,hZ,hz,hb⟩ := normalized ins hc t n p
  let V := fun w => Contacts.time (N w) t [(0,0)] [(n,0)] h
  refine (duration_le hc t n p hh).trans (mul_le_mul_right ?_ _)
  refine le_trans (b := ∫⁻ w, ENNReal.ofReal (scale P N t n p) *
    (Z w + (1 + V w ^ (p+2))) ∂P) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [(depth_and_good hc).2] with w hw
    by_cases hf : V w = ⊤
    · have he : ENNReal.ofReal (scale P N t n p) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (scale_one ins hc t n p))).ne'
      simp [hf,ENNReal.mul_top he]
    rcases le_total (V w) 1 with h₁ | h₁
    · have he := hb w 1 le_rfl
      rw [ENNReal.ofReal_one,one_pow] at he
      exact (mul_le_mul_right h₁ _).trans (he.trans (mul_le_mul_right
        (add_le_add le_rfl (le_add_of_nonneg_right bot_le)) _))
    · have hh' := ENNReal.toReal_mono hf h₁
      rw [ENNReal.toReal_one] at hh'
      have he := hb w (V w).toReal hh'
      rw [ENNReal.ofReal_toReal hf] at he
      exact he.trans (mul_le_mul_right
        (add_le_add le_rfl (le_add_of_nonneg_left bot_le)) _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hZ,
      lintegral_add_left measurable_const, hz, lintegral_const, measure_univ, mul_one]

/-- Specialize the near-end polynomial budget to one contact moment. -/
private lemma duration_cost {lam C : ℝ} (hl : lam < 1) (hc : 0 < C) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 1 ≤ h → ∀ T : ℝ, 0 ≤ T →
      ENNReal.ofReal ((1+h)^p) * (ENNReal.ofReal T * (1 + (1 +
        ENNReal.ofReal (C * Real.exp (C * h^(1-lam)))))) ≤
        ENNReal.ofReal (K * T * Real.exp (K * h^(1-lam))) := by
  let A := max C 1
  have hA : 1 ≤ A := le_max_right _ _
  have e : C ≤ A := le_max_left _ _
  obtain ⟨K,hK,hb⟩ := Cell.PairedEnd.cost (sub_pos.mpr hl) (le_refl (1:ℝ)) hA p
  refine ⟨K,hK,fun h hh T hT => le_trans ?_ (hb h hh T hT)⟩
  let L := A * Real.exp (A * h^(1-lam))
  have hl' : 0 ≤ L := by unfold L; positivity
  have hC : C * Real.exp (C * h^(1-lam)) ≤ L :=
    mul_le_mul e (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e (by positivity)))
      (Real.exp_nonneg _) (by linarith)
  refine (mul_le_mul_right (mul_le_mul_right (add_le_add
    (le_add_of_nonneg_right (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal L))
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hC))) _) _).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hl',
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_one]
  have he : (1+h)^p ≤ 3*h * (1+h)^p :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3*h))

lemma price_duration (h : Inputs.{u}) (p : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
          ∀ h : ℝ, 1 ≤ h → duration P N t n p h ≤ ENNReal.ofReal
            (C * scale P N t n p * Real.exp (C * h^(1-lam))) := by
  obtain ⟨lam,C,hl,hl',hC,hhi⟩ := h.contacts (p+2) (by omega)
  obtain ⟨K,hK,hcost⟩ := duration_cost hl' hC p
  refine ⟨lam,K,hl,hl',hK,?_⟩
  intro Ω _ P _ N hc t ht n hn x hx
  have hm := (hhi Ω P N hc t (lt_of_lt_of_le (by norm_num : (0:Time) < 2) ht)
    _ _ (show Contacts.Separated [(0,0)] [(n,0)] by simp [Contacts.Separated,show 0 < n by omega]) x hx).2.2
  refine (duration_power h hc t n p hx).trans (le_trans ?_
    (hcost x hx _ (zero_le_one.trans (scale_one h hc t n p))))
  exact mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl (add_le_add le_rfl hm)) _) _

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
