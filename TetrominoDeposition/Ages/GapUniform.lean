/-
Le Chen. A uniform upper estimate for the stationary profile over the chosen window. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapHighCost
public import TetrominoDeposition.Ages.GapMarkov
public import TetrominoDeposition.Ages.GapSteerSmall
public import TetrominoDeposition.Ages.GapSlopeTime
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma uniform_upper (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ν.real (Y.high n A ε) ≤ δ := by
  let r := ε/4
  let p := δ/8
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨M,hM,hM'⟩ := Y.slope_tight G hp
  let d := min (r*p) (r/(1+M))
  let η := min p (r/(A+1))
  have hA' := zero_lt_one.trans_le hA
  have hη : 0 < η := by unfold η; positivity
  have hd' : 0 < d := by unfold d; positivity
  have h₁ : (1+M)*d ≤ r := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have h₂ : η*(A+1) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : 2*r+(1+M)*d+η*(A+1) ≤ ε := by
    unfold r at *
    linarith only [h₁,h₂]
  obtain ⟨ρ,hρ,hρ',ht⟩ := G.small_steer hd'
  have hν := G.limit.1
  filter_upwards [Y.grow.eventually ht,Y.slope_time G (A := 1) le_rfl hη,
    Y.window_net G hρ.1 hA hr hp] with n hn he' hw
  obtain ⟨τ,hτ,hs,hc⟩ := hn
  obtain ⟨F,hF,hnet⟩ := hw
  have h₄ := Y.high_cost G n F hF hρ' h₃ hs
  have hi := ((G.inv.2 τ hτ.1).2 0).1
  have hB : 0 < Y.B n := G.B_pos (Y.one n)
  have hcur : (ν.prod X.law).real {z | r*Y.B n < |X.current τ 0 z|} ≤ p := by
    refine gap_markov hi (by positivity) (hc.trans ?_)
    exact (mul_le_mul_of_nonneg_right (show d ≤ r*p from min_le_left _ _) hB.le).trans_eq
      (by ring)
  rw [one_mul] at he'
  have hslope := (he' τ hτ).trans (show η ≤ p from min_le_left _ _)
  have he₅ := h₄.trans (add_le_add (hM' n)
    (add_le_add hcur (add_le_add hslope (hnet τ hτ.1))))
  unfold p at he₅
  linarith only [he₅,hd]

end GapRow

end Diagram

end TetrominoDeposition.Ages
