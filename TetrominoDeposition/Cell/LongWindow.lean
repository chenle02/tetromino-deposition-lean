/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeFrame

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

def LongWindow (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (H : TailParameters)
    (v : ℝ → ℝ) (a T q : ℝ) :=
  ∀ t l : Time, ∀ w e : ℝ, |w| < a → tp T (-3) ≤ edgeDist a w →
    tp T 960 ≤ (l:ℝ) → (l:ℝ) ≤ 2*T → tp T 480 ≤ e → e ≤ tp T 510 →
    ∀ X : ℝ, P.real (stripHigh N M v t l w (width v a l w e) e X) ≤
      (10000000*(envelope H v a w l e/e))^q + T^(-5*q)

lemma window_epochs (hc : MarkedClocks α P N M) (hα : 0 < (α:ℝ))
    (ha : 0 < a) (hc' : 0 < c) (hq : 8 ≤ q)
    (ha' : leftRate (velocity P N (marks ∘ M)) a < (α:ℝ))
    (hm : ∀ d ∈ Ioc (0:ℝ) 1, leftRate (velocity P N (marks ∘ M)) a+c*d^2 ≤
      leftRate (velocity P N (marks ∘ M)) (a+d)) :
    ∀ᶠ T : ℝ in atTop, ∀ H : TailParameters,
      H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H → H.K ∈ usable P N M H a q →
      LongWindow P N M H (velocity P N (marks ∘ M)) a T q := by
  filter_upwards [manyTerminals α hα Ω P N M hc a c q ha hc' hq ha' hm] with T hT
  intro H hH hr hp hk t l w e hw hρ hl hl' he he' X
  simp only [tp,show (960:ℝ)/1000 = 96/100 by norm_num,
    show (480:ℝ)/1000 = 48/100 by norm_num,show (510:ℝ)/1000 = 51/100 by norm_num] at hl he he'
  exact (hT H hH hr hp hk t l w e hw hρ hl hl' he he' X).2

end Chord

end TetrominoDeposition.Cell
