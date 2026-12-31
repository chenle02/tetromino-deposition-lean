/- Le Chen. Square A4. Conditional encounters for the refill boxes. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Estimate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Cuts.Parts.Supply
open Shells.Variables (Scales)

universe u

namespace AnchorTestCount

/-- Choose the two readers at the translated real scale before the
clock model, packed subfamily and exterior weight. -/
theorem law_of_addition (ha : LocalAddition.{u}) (g : ℝ → ℝ) (S : Scales)
    (hg : Cuts.Speed.{u} g) (hs : S.Physical g) : Law.{u} S (g 0) := by
  intro C hC
  obtain ⟨B,hB,hr⟩ := Cuts.Parts.Supply.Packed.weightedOrders ha g S hg hs 2
    hC (show (0:ℝ) < 1/10 by norm_num)
  obtain ⟨t,ht⟩ := eventually_atTop.1 hr
  have hk : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    exact (ENNReal.ofReal_toReal hB.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine ⟨B.toReal+1,max S.t₀ t,by positivity,hs.t₀_ge.trans (le_max_left _ _),?_⟩
  intro r h d D _
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h
  have hpos := hs.t₀_pos.trans_le h₀
  obtain ⟨G,hG,hcommon⟩ := commonTests (ht (6*r) (by linarith) d)
  refine ⟨test S d r G,event S d (g 0) C r G,readers hpos hG,?_⟩
  intro Ω _ P _ N hn
  have ho := hcommon Ω P N hn
  refine ⟨fun _ hz => success hn hz ho,fun I hp f _ hf => ?_⟩
  exact (estimate hn hs h₀ ho hp hf).trans (mul_le_mul_of_nonneg_right hk bot_le)

/-- with the unconditional redraw and the weighted count. -/
theorem fromAddition : FromAddition.{u} := by
  intro ha
  exact ⟨fun _ _ _ _ _ hn => redraw hn,law_of_addition ha⟩

end AnchorTestCount

/-- from the local addition experiment of A3. -/
theorem anchorCount : LocalAddition.{u} → AnchorCount.{u} :=
  AnchorTestCount.fromAddition

end TetrominoDeposition.Sh
