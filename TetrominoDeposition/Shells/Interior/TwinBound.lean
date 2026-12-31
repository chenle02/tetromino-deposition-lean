/-
Le Chen. Probability of any successful list in the paired sample space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinTrials
public import TetrominoDeposition.Shells.Interior.TwinSupply
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

open Diameter (grid grid_card)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

def TwinHit (K U h b : ℝ) (m : ℕ) (a t : ℝ) (Z : Cell.Copies) : Prop :=
  TwinRecord m (grid (K*m+1)) U
    (fun j i => TwinNear a t (D.W t) U (b*D.B t) (h*D.W t) j i Z)

lemma twin_bound {K U : ℝ} (hK : 0 ≤ K) (hU : 0 < U) (hs : Separation D.μ D.S) :
    ∃ h b : ℝ, 0 < h ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ (m : ℕ) (a : ℝ),
      (D.law.prod D.law).real {ω | TwinHit D K U h b m a t (twinReadout D ω)} ≤
        twinRate K m := by
  obtain ⟨p,hp,hc⟩ := twin_count D hU
  obtain ⟨h,b,h₁,h₂,h₃⟩ := twin_trial D hU hp hs
  refine ⟨h,b,h₁,h₂,?_⟩
  filter_upwards [h₃,eventually_gt_atTop (0:ℝ)] with t ht ht'
  intro m a
  obtain ⟨E,he,hr⟩ := ht a
  have hb := hc ht' E he m (grid (K*m+1))
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right (grid_card
    (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← (twin_map D).map_eq]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (twin_map D).measurable.aemeasurable _)
  filter_upwards [twin_support D] with ω hω
  rintro ⟨u,h₄,h₅,J,hJ,hj,hh⟩
  exact ⟨u,h₄,h₅,J,hJ,hj,fun j hi =>
    ((hr j (u j)).2 (twinReadout D ω) hω.1 hω.2).mpr (hh j hi)⟩

end TetrominoDeposition.Shells.Interior
