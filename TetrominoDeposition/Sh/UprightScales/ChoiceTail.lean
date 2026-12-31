/-
Le Chen. I4a, following SQ1 Q4c. Loss and displacement bounds for any near-optimal
reader. Adapted from Sh/Scales/ChoiceTail.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceReader
public import TetrominoDeposition.Ages.ChoiceTailUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales.Control

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Ages.Diagram (choiceScale choiceScale_lower choiceRate choiceCost choice_tail_units
  tail_moments choiceCost_pos)

variable {v D l C c k K M : ℝ} {r : Time} {Z : Ω → ℤ}

def fails (N : Ω → Counts) (r : Time) (v D w z : ℝ) (Z : Ω → ℤ) : Set Ω :=
  {ω | z*w < |(Z ω : ℝ)| ∨ best (3/4) (N ω) full 0 r (Z ω) 0 < ↑((r:ℝ)*v - z*D)}

lemma near_tail (hn : Clocks P N) (ht : Tails.{u} v r D l C c)
    (hl : 0 < l) (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M)
    (hz : ∀ᵐ ω ∂P, near r (M*D) (N ω) (Z ω)) (z : ℝ) :
    P.real (fails N r v D (D/l) z Z) ≤ choiceCost c C (2*M)*Real.exp (-choiceRate c C (2*M)*z) := by
  have hM' : 1 ≤ 2*M := by linarith only [hM]
  refine choice_tail_units hc hC hM' (measureReal_le_one.trans (by norm_num)) ?_
  intro t h₁ he
  obtain ⟨hu,hd⟩ := ht Ω P N hn t h₁
  have hb := hu {0} (by
    rintro i rfl j rfl
    rw [sub_self,abs_zero]
    exact (div_pos hD hl).le)
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add hb (hd r le_rfl)).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hz] with ω hω hfail
    obtain ⟨a,ha,hm⟩ := hω
    refine or_iff_not_imp_right.mpr fun h => ?_
    have hlo : (r:ℝ)*v - score (3/4) (N ω) full 0 (initialWindow r) .output 0 ≤ t*D :=
      le_of_not_gt h
    have he' : 4*t + 2*M ≤ z := by
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (choiceScale_lower c C hM') (zero_le_one.trans h₁),
        le_mul_of_one_le_left (zero_le_one.trans hM) h₁]
    rcases hfail with hfail|hfail
    · refine ⟨r,le_rfl,0,rfl,Z ω,a,by rwa [tsub_self],?_⟩
      rw [Int.cast_zero,sub_zero]
      rw [← mul_div_assoc] at hfail
      linarith only [hm,hlo,(div_lt_iff₀ hl).mp hfail,mul_le_mul_of_nonneg_right he' hD.le]
    · rw [ha,WithBot.coe_lt_coe] at hfail
      exfalso
      linarith only [hfail,hm,hlo,mul_le_mul_of_nonneg_right
        (show t+M ≤ z by linarith only [h₁,hM,he']) hD.le]
  · rw [neg_mul]
    linarith only [mul_pos hC (Real.exp_pos (-(c*t)))]

lemma near_good (hn : Clocks P N) (ht : Tails.{u} v r D l C c)
    (hl : 0 < l) (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M)
    (hz : ∀ᵐ ω ∂P, near r (M*D) (N ω) (Z ω)) (hm : Measurable Z)
    (hk : 0 < k) (h₁ : k ≤ choiceRate c C (2*M)) (h₂ : choiceCost c C (2*M) ≤ K) :
    Integrable (fun ω => (Z ω : ℝ)) P ∧
    (∀ᵐ ω ∂P, best (3/4) (N ω) full 0 r (Z ω) 0 ≠ ⊥) ∧
    ∀ z : ℝ, 1 ≤ z → P.real (fails N r v D (D/l) z Z) ≤ K*Real.exp (-(k*z)) := by
  have h (z : ℝ) (hz' : 1 ≤ z) :
      P.real (fails N r v D (D/l) z Z) ≤ K*Real.exp (-(k*z)) := by
    refine (near_tail hn ht hl hD hc hC hM hz z).trans (mul_le_mul h₂
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ((choiceCost_pos c hC _).le.trans h₂))
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hz'))
  refine ⟨?_,?_,h⟩
  · have hme : Measurable fun ω => (Z ω : ℝ) := (measurable_of_countable _).comp hm
    have hi := (tail_moments (f := fun ω => |(Z ω : ℝ)|) (C := K) (continuous_abs.measurable.comp hme).aemeasurable
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hk (div_pos hD hl) (by
        intro z hz'
        rw [neg_mul]
        refine le_trans (measureReal_mono ?_) (h z hz')
        exact fun _ hω => Or.inl hω)).1
    exact hi.mono' hme.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).le)
  · filter_upwards [hz] with ω hω
    obtain ⟨a,ha,_⟩ := hω
    rw [ha]
    exact WithBot.coe_ne_bot

end TetrominoDeposition.Sh.UprightScales.Control
