/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.IntervalAdmissible

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

structure IntervalData (ρ : Measure Film) (H : TailParameters) (v : ℝ → ℝ)
    (a w X R A r q C : ℝ) (T : Time) : Prop where
  ord : RangeOrder H q R A
  big : 2 ≤ A
  delta : H.δ ≤ 1/10000
  slope : |w| < a
  level : 1 ≤ r
  cvx : ConvexOn ℝ univ v
  even : ∀ z, v (-z) = v z
  atTime : (T:ℝ) = X
  positive : 1 ≤ X
  constant : 1 ≤ C
  grids : gridsHold ρ T v a w R C A (R^(-(12000:ℝ))*r^(-q))
    (fun s => heightScale H v a w s r) (fun s => widthScale H v a w s r)
  bands : bandsHold ρ T v w R (widthScale H v a w T r) C A (R^(-(12000:ℝ))*r^(-q))
    (fun s => heightScale H v a w s r)
  frame : ∀ s : Time, (s:ℝ) ∈ Icc (X/R) (2*X) →
    RangeFrame H v a w X R A r q s (widthScale H v a w X r) (heightScale H v a w s r)
  fresh : ∀ s : Time, (s:ℝ) ∈ Icc (X/R) (2*X) → ∀ E, 0 ≤ E → E ≤ R^4*heightScale H v a w s r →
    uniformLinks ρ s v a w E (A*heightScale H v a w s r) (R^(-(12000:ℝ))*r^(-q))

lemma grid_duration (hi : i < j) (hj : (j:Time)*s = T) :
    s ≤ T ∧ gridTime s i + s ≤ T := by
  rw [← hj,← grid_succ]
  have h₁ : (1:Time) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  exact ⟨le_mul_of_one_le_left (by positivity) h₁,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity : 0 ≤ s)⟩

end Chord

end TetrominoDeposition.Cell
