/-
Le Chen. Positive margins in the panel and grid exponents. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {d : ℝ}

lemma power_xi (h : S.Physical v) (hd : 0 < d) : 0 < xi S d ∧ xi S d < d/60 := by
  have hb := h.a_pos.trans h.ab
  have hu : 0 < 1-2*S.b := by linarith only [h.b_lt]
  unfold xi
  exact ⟨by positivity,by linarith only [mul_pos hb hd]⟩

lemma power_pos (h : S.Physical v) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) :
    0 < xi S d ∧ 0 < cutExponent S d ∧ cutExponent S d < 1 ∧
      0 < eta S d ∧ eta S d < 1 := by
  obtain ⟨hx,hx'⟩ := power_xi h hd.1
  have hd' := hd.2.trans_le (min_le_right _ _)
  have hc : cutExponent S d = 9*xi S d/4 := by unfold cutExponent xi; ring
  have hc₀ : 0 < cutExponent S d := by rw [hc]; positivity
  refine ⟨hx,hc₀,by linarith only [hd',hx',hc],?_,?_⟩
  · exact lt_min (half_pos hx) (mul_pos h.a_pos (by positivity))
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hx',hd'])

lemma power_identity (S : Scales) (d : ℝ) :
    xi S d + 4*cutExponent S d + d/6*(2*S.b) = d/6 := by
  unfold cutExponent xi
  ring

end TetrominoDeposition.Shells.Diameter
