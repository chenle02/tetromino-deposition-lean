/-
Le Chen. From repeated halvings along the hits to a uniform power gap. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPowerHits
public import TetrominoDeposition.Ages.GapPowerTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma gap_power {A K cap M : ℝ} {N : ℕ} (hA : 1 < A) (hK : 0 < K)
    (hcap : cap ∈ Ioc (0:ℝ) 1) (hM : 1 < M) (hN : 1 ≤ N)
    (a c C γ V ζ b : ℝ) (ha : 0 < a) :
    ∃ ξ q d D : ℝ, 0 < ξ ∧ 1 < q ∧ 0 < d ∧ 0 < D ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      X.ScoreBounds a c C → X.SpeedInput a γ V → X.FlatRatios cap ζ A b K →
      ∀ T : ℕ → ℝ, (∀ i : ℕ, 1 ≤ T i ∧ T i ≤ M^(i+1) ∧ A*T i ≤ T (i+1)) →
      (∀ i : ℕ, X.slope 0 (1/8) cap (T (i+N)) ≤ X.slope 0 (1/8) cap (T i)/2) →
      X.SpeedGap cap ξ q d D := by
  let Y := max (2*A) (M^N)
  have hY : 2 < Y := lt_of_lt_of_le (by linarith only [hA] : 2 < 2*A) (le_max_left _ _)
  obtain ⟨ξ,hξ,hξ',hp⟩ := gap_power_exponent hY
  let D := 4*max 1 K
  have hD : 1 ≤ D := by
    unfold D
    linarith only [le_max_left (1:ℝ) K]
  have hd := zero_lt_one.trans_le hD
  refine ⟨ξ,ξ⁻¹,((2*D)^ξ⁻¹)⁻¹,D,hξ,(one_lt_inv₀ hξ).mpr hξ',by positivity,hd,?_⟩
  intro Ω _ X hs hv hr T hT hh
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have hc (t : ℝ) (ht : 1 ≤ t) : X.slope 0 (1/8) cap t ≤ 1 :=
    (cutoff_greatest hv hcap.1 (zero_lt_one.trans_le ht)
      (envelope_pos (θ := 1/8) hs hu ht) 0).1.1.2.trans hcap.2
  have hl := gap_power_hits hM hN hK hY (le_max_right _ _) hξ hp
    (X.slope 0 (1/8) cap) T (fun i => ⟨(hT i).1,(hT i).2.1⟩) hc
    (fun s t hst ht => (hr s hst t ht).2.2.2.2.1) hh
  exact ⟨hl,gap_power_tilt hs hv ha hcap hξ hD hl⟩

end TetrominoDeposition.Ages.Diagram
