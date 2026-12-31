/-
Le Chen. Comparison of the envelope with every later fluctuation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutPeak
public import TetrominoDeposition.Ages.CutTest
public import TetrominoDeposition.Ages.HorizonMultiplier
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

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β s d ε Q : ℝ}

theorem cut_envelope {α : unitInterval} {L : ℝ} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hL : 1 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ AtFraction.{v} α fun X => ∀ {u T : ℝ}, |u| ≤ a → 1 ≤ T →
      X.OneHorizon k K u θ cap T → X.Multiplier L u θ cap T → ∀ t : ℝ, T ≤ t →
        X.envelope u θ T ≤ R*T^θ*(1+X.fluct t u) := by
  obtain ⟨_,c,C,_,hC,hs⟩ := hi.1
  have hQ := one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_right hC.le)
  have hl := zero_lt_one.trans_le hL
  obtain ⟨U,hU,htest⟩ := cut_test hi ha hcap hc hK hθ hQ (by positivity : 0 < 1/(2*L))
  have hU' := zero_lt_one.trans_le hU
  refine ⟨U+2*L,by positivity,?_⟩
  intro Ω _ X hx u T hu hT ho hm t ht
  obtain ⟨n,hn,hp,_⟩ := hm
  have had : X.Admissible u θ cap T (2^n) := hn.1
  obtain ⟨r,hr,he,hq,hb⟩ := cut_peak (hs Ω X hx).2.2 hu hC hT had.1 hp hθ.1
  have hf := cut_peak_finish hL hU (X.fluct_nonneg r u) (X.fluct_nonneg t u)
    (he.le.trans (mul_le_mul_of_nonneg_right hp (add_nonneg zero_le_one (X.fluct_nonneg r u))))
    (htest Ω X hx hu ho had hr hq t (hr.2.trans ht))
  exact hb.trans ((mul_le_mul_of_nonneg_left hf
    (Real.rpow_nonneg (zero_le_one.trans hT) θ)).trans_eq (by ring))

end Diagram

end TetrominoDeposition.Ages
