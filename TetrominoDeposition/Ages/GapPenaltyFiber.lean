/-
Le Chen. Testing one violating path against the slope of matching sign. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapFitSign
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

variable {β : ℝ} {pos : Bool}

include G in
lemma penalty_fiber {ω : Ω} (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hs : β ≤ ν.real (Y.signSet n β pos)) (hdA : δ*A ≤ ε/4)
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε/4*Y.B n < |Y.dev n P i|} ≤ β/2)
    (he : ω ∈ Signs.signed X 0 (Y.time n) (A*Y.W n) (Y.penaltyLevel n β ε) pos) :
    β/2 ≤ ν.real {P | (P,ω) ∈ Y.costly n A ε δ} := by
  have hν := G.limit.1
  obtain ⟨x,y,hx,hy,hxy,q,hq,hq'⟩ := he
  have hu : ν.real (Y.signSet n β pos) ≤ ν.real {P | ε/4*Y.B n < |Y.dev n P x|} +
      ν.real {P | (P,ω) ∈ Y.costly n A ε δ} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.limit.2.1] with P hP hs'
    refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun hb => ?_
    have ho : Y.out n (P,ω) ∉ Y.high n A (ε/4) := fun ho => hb (Or.inl ho)
    have hc : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ δ :=
      le_of_not_gt fun h => hb (Or.inr h)
    have ht := Y.path_test G n hn hd hP hq hy (le_of_not_gt h) ho hc hdA
    have hm := Y.sign_le G hs' hxy
    change ε/4*Y.B n < Y.gain n (P,ω)
    unfold penaltyLevel at hq'
    linarith only [ht,hm,hq']
  linarith only [hs,hu,hp x hx]

include G in
lemma penalty_cost (hb : 0 < β) (hs : β ≤ ν.real (Y.signSet n β pos)) (hdA : δ*A ≤ ε/4)
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε/4*Y.B n < |Y.dev n P i|} ≤ β/2) :
    β/2 * X.law.real (Signs.signed X 0 (Y.time n) (A*Y.W n) (Y.penaltyLevel n β ε) pos) ≤
      (ν.prod X.law).real (Y.costly n A ε δ) := by
  have hν := G.limit.1
  refine fiber_right (half_pos hb).le
    (gap_signs_null G.kernel le_rfl (zero_le_one.trans (Y.one n)) _ _ _) ?_
  filter_upwards [G.kernel.1] with ω hω
  exact Y.penalty_fiber G hω.1 hω.2 hs hdA hp

end GapRow

end Diagram

end TetrominoDeposition.Ages
