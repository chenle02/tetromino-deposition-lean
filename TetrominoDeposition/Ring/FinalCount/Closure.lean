/-
Le Chen. Separation of distant columns for all large fixed counts.
-/
module

public import TetrominoDeposition.Ring.FinalCount.Transfer
public import TetrominoDeposition.Ring.FinalCount.Reserve
public import TetrominoDeposition.Ring.Apart.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical FinalCount

attribute [local instance] Lift.wordSpace Lift.wordSingleton

theorem finalCount.{u} : FinalCount.{u} := by
  intro α ha
  obtain ⟨exist, split⟩ := apart.{u} α ha
  refine ⟨exist, ?_⟩
  intro B t₀ a R F c ratios hF hc C p hC hp δ t₁ q hd hq noise C₀ ε h₀ he
  obtain ⟨a₀, ha₀, ha₁, room⟩ :=
    split B t₀ a R F c ratios hF hc C p hC hp δ t₁ q hd hq C₀ h₀
  let b := min a₀ (ε/2)
  have hb : 0 < b := lt_min ha₀ (by positivity)
  have hba : b ≤ a₀ := min_le_left _ _
  have hbe : b ≤ ε := (min_le_right _ _).trans (half_le_self he.le)
  obtain ⟨L₁, k, hL₁, hk, main⟩ := room b hb hba
  obtain ⟨D, hD, cost⟩ := charges.{u}
  obtain ⟨L₂, small⟩ := noise (k / (4*D)) (by positivity)
  obtain ⟨L₃, cut⟩ := reserve hb (hba.trans ha₁) hbe
  refine ⟨max L₁ (max L₂ L₃), k/2, hL₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro Ω _ P _ N M hm v pen join short L _ hl T ht heq law S _ Q _ Z hz H ranges n hn x y far
  obtain ⟨hl₁, hll⟩ := max_le_iff.mp hl
  obtain ⟨hl₂, hl₃⟩ := max_le_iff.mp hll
  have ht' := ratios.1.trans ht
  have hA := ratios.2.2.2.1 T ht
  obtain ⟨j, m, hj, lo, hi, hmt⟩ := cut L hl₃ T ht' n hn
  subst n
  let r : Time := ⟨(m:ℝ)/L, by positivity⟩
  have step := main Ω P N M hm pen join short L hl₁ T ht heq r lo hi
  have hsep := transfer (by omega : 3 ≤ L) (law r) cost step hz j m rfl (ranges j) x y far
  have hloss := absorb (by linarith : 0 ≤ T) hA heq hD hmt (small L hl₂ T ht heq)
  refine ⟨gap_integrable hz (j+m) x y, ?_⟩
  exact le_of_add_le_add_right ((show (k/2)*B T + (k/2)*B T ≤ k*B T by linarith).trans
    (hsep.trans (add_le_add le_rfl hloss)))

end TetrominoDeposition.Ring
