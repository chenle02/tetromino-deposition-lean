/-
Le Chen. Uniform bound and all three terminal comparisons for the least dyadic. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.LargeHalf
public import TetrominoDeposition.Ages.HorizonSteer
public import TetrominoDeposition.Ages.AdmitLarge
public import TetrominoDeposition.Ages.TerminalScale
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

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β ε Q : ℝ}

theorem horizon_multiplier {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ R : ℝ, 2 ≤ R ∧ AtFraction.{v} α fun X => ∀ {u T : ℝ}, |u| ≤ a → 1 ≤ T →
      X.OneHorizon k K u θ cap T → ∀ W : ℝ, R ≤ W → X.Multiplier W u θ cap T := by
  obtain ⟨R,hR,hb⟩ := large_half hi ha hcap hc hK hθ
  obtain ⟨h,c,C,hc',hC,hs⟩ := hi.1
  obtain ⟨M,H,_,_,hv⟩ := hi.2
  refine ⟨R,hR,?_⟩
  intro Ω _ X hx u T hu hT ho W hW
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  have hv' := (hv Ω X hx).2.1
  obtain ⟨n,hn⟩ := least_dyadic (admit_large h hk hs' hv' hu hc' hC hcap.1 hT θ)
  have hP := (dyadic_bound hR (hb Ω X hx hu ho) hn).trans hW
  have had : X.Admissible u θ cap T (2^n) := hn.1
  exact ⟨n,hn,hP,terminal_scale hs' hv' hu hcap.1 hT had.1 hP⟩

end Diagram

end TetrominoDeposition.Ages
